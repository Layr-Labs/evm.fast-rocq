From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
From Stdlib Require Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.

Module QcSm.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3 Qiz Qsx Qi2 QoY.
Import Qyy QE5 QAL QbBt Qa3C QaOT Qa7I Qaxk Qboq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QbLZ.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>YaMu c|_=>0 end.
Definition log_base:N:=YZh+3700.
Definition log_next(c:panSem.v 64)(l:env)(_ :world)(j:N):Prop:=
exists d,assoc cap_key l=Some d /\ j+YRG*potential d<=log_base+YRG*potential c.
Local Opaque YRG YZh.
Lemma log_go(c len:panSem.v 64)w:
goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",len)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YTF,YPJ,YaoM,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?Ydg1 in *;try exact I.
all:try(unfold log_next,cap_key;eexists;split;[reflexivity|]).
all:try(unfold after,log_base in *;lia).
all:lazymatch goal with H:Ybkb[_;_;Val(Word ?n)]_,G:(if word_cmp Lower ?c _ then _ else _)<>_ |- _ =>
cbn[Ybkb]in H;pose proof(Yegc c n H G)as Step;
pose proof(N.mul_le_mono_l(N.succ(YaMu(c*n2w 2+n2w 1024)%w)) (YaMu c)YRG ltac:(lia))as Less;
rewrite N.mul_succ_r in Less;cbn[potential];unfold after,log_base in *;lia end.
Qed.
Definition slot {F} (s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end.
Definition has_cap {F} (s:state 64 F)c:=forall u,FLOOKUP(locals s)cap_key=Some u ->u=c.
Lemma slot_cap {F}(s:state 64 F):has_cap s(slot s cap_key).
Proof. intros u H;unfold slot;now rewrite H. Qed.
Lemma log_row_next {F}(s t:state 64 F)c j:
mapped s ->has_cap s c ->evaluate(log_row,s)=(None,t) ->
source_work YI log_row s=Some j ->
exists d,has_cap t d /\ j+YRG*potential d<=log_base+YRG*potential c.
Proof.
intros M A E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YLW s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,c);(strlit "dep_n",slot s(strlit "dep_n"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(YfA x cap_key)as[->|].
- injection D as <-;exact(A u U).
- destruct(YfA x(strlit "dep_n"))as[->|];[injection D as <-;unfold slot;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go c _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&D&Pay). exists d;split;[intros z Z;exact(Env _ _ _ D Z)|exact Pay].
Qed.
End QcSm.

Module Qdhc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QRB Qb3 Qay.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3 Qiz Qsx Qi2 QoY.
Import Qyy QE5 QAL QbBt Qa3C QaOT Qa7I Qaxk Qboq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QcSm QbLZ Qb6.
Import QddD Qczt.
Definition value_at {F}(s:state 64 F):=match FLOOKUP(locals s)cap_key with Some v=>v|None=>ValWord(n2w 137438953472)end.
Definition balance {F}(s:state 64 F):=YRG*potential(value_at s).
Lemma found {F} (s:state 64 F):has_cap s(value_at s).
Proof. intros x H;unfold value_at;now rewrite H. Qed.
Lemma credit_le {F} (s:state 64 F)c:has_cap s c->balance s<=YRG*potential c.
Proof.
intros A;unfold balance,value_at;apply N.mul_le_mono_l.
destruct(FLOOKUP _ _)as[x|]eqn:H;[rewrite(A _ H);lia|apply N.le_0_l].
Qed.
Definition left {F}(r:option(panSem.result 64))(s:state 64 F):=match r with None=>balance s|_=>0 end.
Definition carries {F}(p:prog 64)(n:N):=forall(s:state 64 F)r t h,mapped s->evaluate(p,s)=(r,t)->r<>Some TimeOut->source_work YI p s=Some h->h+left r t<=n+balance s.
Lemma capacity_window {F} guard base key scale stride byte :
Yb0j log_row=Some(byte,indexed_address base key scale) ->
nested_stride base log_row=Some 0 -> nested_stride key log_row=Some stride ->
0<stride*scale<=32 ->
let cost:=YI(While guard log_row)in @carries F(While guard log_row) (cost+YanR+(cost+log_base)*Yj2(stride*scale)).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+YZx base key scale stride st).
set(fuel:=fun st c=>(cost+log_base)*rank st+YRG*potential c).
assert(bound:h+left r t<=cost+YanR+fuel s(value_at s)).
{ eapply(Yfs6 YI guard log_row(fun st k=>mapped st /\exists c,has_cap st c /\ k=fuel st c)YanR balance);
[intros st z[_[c[A ->]]];unfold fuel;pose proof(credit_le _ _ A);lia| |split;[exact M|exists(value_at s);split;[apply found|reflexivity]]|exact E|exact good|exact W].
intros st k v res u[Map[c[A0 ->]]]G nz clk B nt j J.
pose proof(YdE0 F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia|exact(Qczt.no_brk log_row eq_refl _ _ B)].
all: destruct(Ya4K _ _ _ _ _ _ read B ltac:(auto))as[val V];
destruct(Y5V _ _(dec_clock st)_(proj2 Map)V)as(w & A & inside);
destruct(YajT _ _ _ _ _ A)as(p & i & P & I & Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
destruct(log_row_next(dec_clock st)u c j Map A0 B J)as(d&Cap&Pay).
assert(L:rank u<rank st).
{ unfold rank,YZx;rewrite(Yud _ _ _ _ _ scale p' i'),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Y9M;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u d);split;[unfold fuel;lia|split;[split;[exact(YP _ _ _ _ B Map)|exists d;auto]|unfold fuel;fold cost;lia]].
}
unfold balance;unfold fuel in bound;assert(S:rank s<=Yj2(stride*scale)).
{ unfold rank,YZx.
unfold Yj2;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
End Qdhc.

Module QdYf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QRB Qb3 Qay.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3 Qiz Qsx Qi2 QoY.
Import Qyy QE5 QAL QbBt Qa3C QaOT Qa7I Qaxk Qboq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QcSm QbLZ Qb6.
Import Qdhc.
Local Open Scope fmap_scope.
Lemma paid_dec {F} key sh e q n:key<>cap_key -> @carries F q n -> @carries F(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Ne Q s r t k M E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;cbn[left];lia].
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
pose proof(Q(set_var key v s)_ _ _ M B Nt J)as P.
unfold left,balance,value_at in *;cbn[set_var set_locals locals]in *;rewrite FLOOKUP_UPDATE in P. destruct(decide _)in P;[congruence|].
destruct(FLOOKUP(locals s)key);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;lia.
Qed.
Lemma paid_inc {F} x e:x<>cap_key ->@carries F(Assign Local x e)(YI(Assign Local x e)).
Proof.
intros N s r t k M E Nt W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;cbn[left];try lia.
unfold balance,value_at;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|lia].
Qed.

Lemma seq_fee {F} p q a b:@carries F p a->@carries F q b->@carries F(Seq p q)(1+(a+b)).
Proof.
intros P Q s r t k M E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(P _ _ _ _ M L Nt J);injection W as <-;change(1+j+left(Some z)u<=1+(a+b)+balance s);cbn[left]in *;lia.
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ _ M L ltac:(discriminate)J)as X;cbn[left]in X.
pose proof(Q _ _ _ _(YP _ _ _ _ L M)E Nt Hw).
injection W as <-;change(1+(j+h)+left r t<=1+(a+b)+balance s);lia.
Qed.
Definition log_extra:N:=Eval vm_compute in YanR+(4+log_base)*Yj2 8.
Theorem log_loop_work F:@carries F log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity || discriminate)).
Qed.

Theorem row_fee F:@carries F YTF(100+log_extra).
Proof.
assert(P:exists x,@carries F YTF x /\ x<=100+log_extra).
{ eexists;split. - do 4(eapply paid_dec;[discriminate|]). eapply seq_fee;[apply log_loop_work|apply paid_inc;discriminate]. - vm_compute;discriminate. } destruct P as(x&P&L);intros s r t k M E G W;specialize(P s r t k M E G W);lia.
Qed.
End QdYf.

Module Qdhd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QRB Qb3 Qay.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3 Qiz Qsx Qi2 QoY.
Import Qyy QE5 QAL QbBt Qa3C QaOT Qa7I Qaxk Qboq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QcSm QbLZ Qb6.
Import Qdhc QdYf.
Import QcP5.
Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*31457280+YRG*37.
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=31457280 ->Ybdu n s i ->
mapped s ->evaluate(YPJ,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YPJ s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YI(While Ybxa YTF)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(Ycbl YI Ybxa YTF(fun st k=>mapped st /\ exists j,Ybdu n st j /\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map & x & Ix & ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhS(strlit "i")YTF 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(YeXE st u n x v _ Small Ix G nz B ltac:(auto))as Next;
pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);
assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);
rewrite N.mul_add_distr_l,N.mul_1_r in L0;
exists(fuel u(x+1));unfold fuel;fold cost;rewrite <-L0;split;[lia|split;[exact(conj(YP _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,YaMu;destruct(value_at s)as[[m]| |];lia).
unfold fuel,balance in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*31457280+YRG*37);nia.
Qed.
Print receipt_extra.
End Qdhd.

Module QcBc.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaC Qat QaP QaL QaF QZ Qad Qtc Qaf QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak.
Import QdR Qgt Qsj Qcq QkP QaT Qcu Qpw Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QiB QcA QfE Qf9.
Import Qcm Qn0 Qab QaJ Qf1 QaW Qfw QaKY QaMI.
Import QgV Qb3 Qac QhD QbG Qib Qag Qaa Qau QdC QcB Qai QaN.
Import Qcx Qwr QCB QvA QpJ QhO QKW QJP QLF QD0.
Import QGn QMc QKm QJV Q7g Qaca Q91.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT QaH Qay Qtt QN QT QQ QJ Qaj QeI.
Import QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv.
Import Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ Qyp.
Import QLY QMU QM1 Qa1 QwN Qxn Qtk QhZ QcS QNf Qdn.
Import QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam.
Import QkM Qqt QkE QsZ QjV Qgi Qgl QrN Qqf QhM Qaq2 QI6.
Import Qml Qb6.
Import string.
Import QUo QLl Qdt QG3 QbP QpT QPo QsE Q5z Q6B QD7 QDk.
Import QDB QbEK QbBr QvI QoY QXL QmQ QaDZ.

Import Qu1 QnN QaX Qae QcL Qaw QiJ Qh4 QaRr QnC QaKr Qyy QAL Qa3C Qb0t.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Qa4S Qdhd.
Import QRX QLz Qgi.
Definition layer0:=(strlit "record_pre_state_read",price_of refreshed guestFn_record_pre_state_read)::refreshed.
Definition layer1:=(strlit "get_pre_state_account_optional",price_of layer0 guestFn_get_pre_state_account_optional)::layer0.
Definition layer2:=(strlit "get_account_optional",price_of layer1 guestFn_get_account_optional)::layer1.
Definition layer3:=(strlit "get_account",price_of layer2 guestFn_get_account)::layer2.
Definition nodes:=(strlit "nodedb_lookup",price_of layer3 guestFn_nodedb_lookup)::layer3.
Definition YfEU:=(strlit "ws_get_code",price_of nodes guestFn_ws_get_code)::nodes.
Definition keyed:=(strlit "sk_make",price_of YfEU guestFn_sk_make)::YfEU.
Definition layer4:=(strlit "get_code",price_of keyed guestFn_get_code)::keyed.
Definition layer5:=(strlit "ext_code_of",price_of layer4 guestFn_ext_code_of)::layer4.
Definition layers:=Eval vm_compute in List.firstn 9 layer5.
Definition recent:=layers++refreshed.
Lemma Ykzs:Y0V recent.
Proof. apply YbJb;[exact account_prices_ok|vm_compute;reflexivity]. Qed.
Definition YdmI s:=rate_quote(Yl0(over recent)2) (over recent) (Ydb[(strlit "process_unchecked_system_transaction",s);(strlit "alloc",84)])100%nat(Yh guestFn_process_checked_system_transaction).
Eval vm_compute in List.map snd layers.
Eval vm_compute in YdmI 0.
Local Opaque Qdhd.receipt_extra Yl0 YPe.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Ykr root start(over recent).
Theorem checked_paid s c:Ych C root start(Yh guestFn_process_unchecked_system_transaction)s ->YdmI s=Some c ->
Ych C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(Yaki C root start _ _ _ _ _ _ YcEB(Yaki C root start _ _ _ _ _ _ QNp.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(Ybi0 C _ _ _ root start(fun p n H=>YQU _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
End Price.
End QcBc.

Module QdYg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz QbVO Qb7H.
Import QcA5.
Import QcA7.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition YbGJ:N:=1561000107300782718191.
Print YbGJ.
Lemma YiKx:marked_open YbX9(fun _ _=>None)known_symbol YO8=Some(YbGJ,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem Yetm cost:region_quote YbX9 silent(known_env cost)YO8=Some(open_value cost(YbGJ,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ YiKx).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply Yaew].
Qed.
End QdYg.

Module QdYh.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QbL8 QaaX.
Import QaZu Qa0H.
Import Qbbr Q4f QbMh.
Import Qbos Qbvs.
Import QbBE.
Theorem hot_frames_flat five rate cheap dear deposit last terminal middle high clean:
cheap<=dear ->five<=dear*5 ->middle<=last ->cheap<=middle ->middle+deposit<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+Qbbs.storage_cheap<=cheap ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>Ycav QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>hash_split QG.entry_call(set_clock k s0)rate cheap) ->YGj rate YU terminal ->
covered_starts(fun _ _ s0 k=>QbBE.whole_split QG.entry_call(set_clock k s0)rate high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yar sys ->
Ych rate Yar sys(Yh guestFn_run_frames) (YavI terminal YBu(dear*(YBu+98)+last))).
Proof.
intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _(YaI _ _ Split(YaI _ _ Hash Old)) (YaI _ _ Med Cl)))(YaI _ _(YaI _ _(YaI _ _ Dear Done)YbaF)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & (Rounds & HashRows & OldRows) & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _)sys Top.
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
refine(YcQM _ _(money dear deposit last)terminal rate _ _
(YoE rate _ _ Yar sys YU terminal Top Row)_ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QbBE.priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last D Prem Pay Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+ intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+ exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
pose proof(YJn h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite <-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YBu+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End QdYh.

Module QdYi.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QZd Qam Qbj Qf2 Qa1 Qb0.
Import panProps.
Import words.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yc7a(p:prog 64):=match p with
|Dec k One _(Seq(If _ _ _) (If _ _ _))=>bool_decide(k=strlit "done")
|_=>false end.
Definition catches_driver(p:prog 64):=match p with
|Call(Some(_,Some _))f _=>negb(outside_driver f)
|_=>false end.
Definition YfuP f:=outside_names YFD f || bool_decide(f=strlit "process_transaction").
Lemma round_only:Yc7a YU=true /\
forallb(YaE Yc7a outside_driver)(functions guestAst)=true /\
forallb(YaE catches_driver YfuP)(functions guestAst)=true /\
excludes_site catches_driver YfuP Yd1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition clean(r:option(result 64)):=match r with
|None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True
|_=>False end.
Local Ltac resume_entry H :=
destruct H as(vs & Args & Lookup & Nonzero);
rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma clean_edge {F} p(s:state 64 F)q u:code s=Yi ->
child_run p s q u ->catches_driver p=false ->clean(fst(evaluate(p,s))) ->
clean(fst(evaluate(q,u))) \/ excludes_site Yc7a outside_driver q=true.
Proof.
intros C Edge Safe;destruct Edge;
rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s |+ (x,val))s).
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));auto.
- destruct(evaluate(p,s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct kind as[[dst[[tag[k h]]|]]|].
+ intros;right;refine(Yeh _ _(proj1(proj2 round_only))_ _ _ _ _ _ C H _).
exact(proj1(Bool.negb_false_iff _)Safe).
+ resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
+ resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.

Theorem Yjvw {F} (s t x:state 64 F):
code s=Yi ->evaluate(Yd1,s)=(None,t) ->
reached Yd1 s YU x ->exists y,evaluate(YU,x)=(None,y).
Proof.
intros C Run Path.
destruct round_only as(Mark & Closed & Tables & Top).
assert(W:forall q u,reached Yd1 s q u ->
clean(fst(evaluate(q,u))) \/excludes_site Yc7a outside_driver q=true).
{ intros q u R;induction R.
- left;rewrite Run;exact I.
- pose proof(YN _ _ C _ _ R)as Cp.
destruct IHR as[Ok|No].
+ exact(clean_edge _ _ _ _ Cp H(YaT _ _ Tables _ _ _ _ C Top R)Ok).
+ right;exact(YDk _ _ Closed _ _ _ _ Cp H No). }
destruct(W _ _ Path)as[Yes|No].
- destruct(evaluate(YU,x))as[[r|]y]eqn:E;[|eauto].
pose proof(YamX _ _ _ E)as Flow;destruct r;contradiction.
- change(excludes_site Yc7a outside_driver YU=true)in No;vm_compute in No;discriminate.
Qed.
End QdYi.

Module QdYj.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QbL8 QaaX.
Import QaZu Qa0H.
Import Qbbr Q4f QbMh.
Import Qbos Qbvs.
Import Qbd5.
Import QdYi Qb0 Qa8.
Theorem Yjvk five rate cheap dear deposit last terminal middle high clean:
cheap<=dear ->five<=dear*5 ->middle<=last ->N.max(cheap*3) (6*five)<=middle ->N.max middle(N.max cheap 4100000000000+deposit)<=dear*98 ->high<=dear*98 ->high+deposit<=dear*196 ->clean+last<=deposit ->
covered_starts(fun _ _ s0 k=>Qbd5.focused_split QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+Qbbs.storage_cheap<=last ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>Qbd5.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qbd5.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qbd5.hash_split QG.entry_call(set_clock k s0)rate cheap) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU terminal) ->
covered_starts(fun _ _ s0 k=>Qbd5.whole_split QG.entry_call(set_clock k s0)rate high) ->
covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Yd1 row ->
evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->
Ych rate Yar sys(Yh guestFn_run_frames) (YavI terminal YBu(dear*(YBu+98)+last))).
Proof.
intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Med Cl Cs Cc Old Hash Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _(YaI _ _ Split(YaI _ _ Hash Old)) (YaI _ _ Med Cl)))(YaI _ _(YaI _ _(YaI _ _ Dear Done)YbaF)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & (Rounds & HashRows & OldRows) & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _)row fin sys Root Run0 Site.
pose proof(Yn _ _ _ _ _ _ Root Site)as Top.
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(Map0 & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
assert(OnRow:Ych rate Yar sys YU terminal).
{ intros a R Ma Ha.
destruct(Yjvw row fin a(eq_trans(YlG _ _ _ _ Root)(proj1 Map0))Run0(Yn _ _ _ _ _ _ Site R))as(y & Y).
exact(Row a y(Yn _ _ _ _ _ _ Top R)Y Ma Ha). }
refine(YcQM _ _(money dear deposit last)terminal rate _ _
OnRow _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(Qbd5.priced_rounds input ctxt s0 k rate cheap five middle high clean dear deposit last D Prem Pay Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Rounds HashRows OldRows Cs Cc Medium _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+ intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+ exact Fin.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
pose proof(YJn h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite <-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YBu+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End QdYj.

Module QdYk.

Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import Qaej QNY.
Import QadZ QN7 QKF QMo QLq QaaI Qaek Qael Qad0 Q5l QadK QUg Q6k.
Import QNZ Qaug Q1d QQx QczV QaaX Qbs1 QczW Q47.
Import Qbqr Q4f Qbvs QdYh.



Import QceN QdYj Qb0.


Definition small_round:=Eval vm_compute in N.max QbQ4.push_price((QbVG.Ybzg+2)/3).
Definition unit_fee:=Eval vm_compute in N.max(N.max small_round((five_fee+4)/5))
(N.max((N.max QbQ1.dry_price(4100000000000+frame_deposit)+97)/98) (N.max((QbBK.whole_price+97)/98) ((QbBK.whole_price+frame_deposit+195)/196))).
Lemma expanded:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>Qbd5.hash_split QG.entry_call(set_clock k s0)lean_rate small_round).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _
(QcAv.Yg84 G)
(QcRh.cheap_rounds G))).
intros input ctxt s0 k(Rows & Quick);split.
2:{ assert(Q:QbQ4.push_price<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:QbVG.Ybzg<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Print small_round.
Print unit_fee.
Definition joint_frames_total:=Eval vm_compute in YavI QbBJ.YcNn YBu(unit_fee*(YBu+98)+last_round).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Yd1 row ->
evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->
Ych lean_rate Yar sys(Yh guestFn_run_frames)joint_frames_total).
Theorem joint_frames:Ys9 Yi8 ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)Yd1 row ->
evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->
Ych lean_rate Yar sys(Yh guestFn_run_frames) (YavI QbBJ.YcNn YBu(unit_fee*(YBu+98)+last_round)))).
refine(Yjvk five_fee lean_rate small_round unit_fee frame_deposit last_round QbBJ.YcNn QbQ1.dry_price QbBK.whole_price QbBJ.Ybp5 _ _ _ _ _ _ _ _(QcAi.split_given YIk G) (QbBJ.Ydqx YIk G)_ _(selfish G) (hashed G) (expanded G) (QbBJ.Yilf YIk G) (QbBK.whole_given YIk G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:Yjj YDV YDg ->YJF ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(Ybki(Y9T YU _ _ A)C)). Qed.


Print joint_frames_total.
End QdYk.

Module Qdhe.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn QqD QaVP QaXm Qhw QpK.
Import Qi2 Qnj Q5r QTk Qcy7.
Open Scope N_scope.

Import Qb0K Qb67 QczY QbQF.
Local Opaque evaluate Yi.
Definition Yemy:=(1%nat,(strlit "bn254_pairing_check",[top;top])).
Definition YdqI:=Eval vm_compute in YanY Y3k(zero_row::YcPJ)Yemy.
Definition Yemx:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition Yemz t:=match record_body Y3k t 400 Yemx[]with Some o=>rc o|None=>0 end.
Definition YdqH:=Eval vm_compute in Yemz YdqI.
Print YdqH.
Eval vm_compute in Yemz YavC.
Eval vm_compute in Yemz(zero_row::YavC).
Lemma YilK: list_eqb YbOT(YanY Y3k(zero_row::YcPJ)Yemy)YdqI=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YilM {F}:List.Forall(row_fine F)YdqI.
Proof.
rewrite <- (Yb2N _ row_same _ _ YilK).
exact(Ygqf Y3k _ Yemy YbYW(List.Forall_cons _(zero_row_fine F) (List.Forall_cons _(Ygpz F)YduV))).
Qed.
Theorem YilL {F}:@Ycm F YI Yemx YdqH.
Proof. refine(Yfwb Y3k YdqI Yemx YdqH YbYW YilM _). vm_cast_no_check(eq_refl true). Qed.
End Qdhe.

Module QdYl.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF QaYj Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qdeq Qa0G QczN Qbye.
Definition lean_rate:N:=90000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YHg root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YPt root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Import QNZ.
Definition YfPY:=least(known(Yeg nil)sharp_rows) (known(fst Yavz) (snd Yavz)).
Definition Yiut:=Eval vm_compute in tier lean_rate YfPY no_loops 100[] (Yh guestFn_pre_modexp).
Print Yiut.
Lemma Yiuz {F} root(start:state 64 F):
Ych lean_rate root start(Yh guestFn_pre_modexp)modexp_paid.
Proof.
refine(grown_paid root start YfPY _ _ _ _).
- apply least_holds;[exact(YmZ root start[] (List.Forall_nil _))|]. apply fine_rows;apply known_ok;exact(proj1(YcmP F))||exact(proj2(YcmP F)).
- vm_compute;reflexivity.
Qed.
End QdYl.

Module Qdhf.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import List.
Import QQ QJ Qh4 Qnj Qqg Qafp QNZ QxZ QDW Qauz Q74 QqD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qbyc Qbvw Qj8.
Definition YbNH:=known(setters |+ (strlit "htab_del",1255862677366)) [].
Definition YbNG:=YbaT(fun _ _ _=>None).
Definition YbOK:=Ypt lean_rate YbNH YbNG[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition Yb9D p:=awalk lean_rate YbNH YbNG[]YbOK 200[]p.
Definition YbvR:=Eval vm_compute in match Yb9D journal_body with Some n=>n|None=>0 end.
Print YbvR.
Lemma YkoI:awalk lean_rate YbNH YbNG[]YbOK 200[]journal_body=Some YbvR.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma YeYk:holds root start YbNH.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(YmI _ _ _ _ _ _(Yg5u F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma YeHM:YPt root start YbNG.
Proof. apply YbrB,YdeP;intros l e q n Q;discriminate. Qed.
Lemma YgYd:List.Forall(Yfp lean_rate root start)YbOK.
Proof.
unfold YbOK;apply YavK;[exact YeYk|exact YeHM|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque YbOK journal_body awalk YbvR YbNH YbNG.
Lemma YkS7 s:reached root start journal_body s ->mapped s ->has_heap s ->YhV lean_rate s journal_body YbvR.
Proof.
intros R M H;refine(YcfZ lean_rate YbNH YbNG[]YbOK root start YeYk YeHM(List.Forall_nil _)YgYd 200%nat journal_body[]YbvR s YkoI R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End Qdhf.

Module QcSn.
Import words.
Import lemmas.
Import asm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QY Qvy Qdf Qbv Qac Qav QaW QazD Qbs QKy QaM Qc0 QaB QaZ Qq8 QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR QauB Qah QqC Qa4e Qab QbB.



Import QN QT Qdt QJ Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaTu QhM Qqf QmQ QpT.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Qau6 Qcn1 QbiX QaQd Qh4 QiJ QG5.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QNZ QxZ Qbvw Qdhf.
Import Lia.
Local Opaque restore_pass YbvR.
Theorem YkBb {F} root(start s:state 64 F):
reached root start YEQ s ->mapped s ->has_heap s ->
Yga lean_rate s YEQ(restore_pass+4+(4+YbvR)*YCO s).
Proof.
intros At M Hp.
refine(paid_early_exit lean_rate root start journal_guard journal_body(fun st n=>n=YCO st)
YbvR restore_pass _ _ _(YCO s)s At M Hp eq_refl).
- apply YFS;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye7 F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+ exact(proj1(YkS7 root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+ exfalso;exact(Yih journal_body eq_refl x t _ E).
- intros st n v res u _ Map -> Guard Nz Pos Run Nt.
assert(Positive:0<YCO st).
{ destruct(Yaj1 st v Guard Nz)as(snap & len & S & L & Less);unfold YCO,Ya in *;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+ exfalso;exact(Yih journal_body eq_refl(dec_clock st)u _ Run).
+ exists(YCO u);split;[exact(YcVc(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.

Definition YeHz:=restore_pass+4+(4+YbvR)*YbC.
Definition YdQI:=Eval vm_compute in 1+(YeHz+2).
Print YdQI.
Theorem YkBc {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->
Ych lean_rate QG.entry_call start(Yh guestFn_state_restore)YdQI.
Proof.
intros start Decl M.
change(Ych lean_rate QG.entry_call start(Seq YEQ(panLang.Return(Const(n2w 0)))) (1+(YeHz+2))).
apply paid_seq.
2:{ apply YFS;[vm_compute;reflexivity|].
intros x r t k _;refine(@Ye7 F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(YeCL before initial Decl)as(Count & Cap).
destruct(YeVX start(proj1 M)Count)with(p:=YEQ)(s:=s)as(n & C & Le).
- intros en Seen _;destruct(YeWg start(proj1 M)Cap _ _ Seen)as(live & Check & Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YeVW start u(proj1 M)R).
- exact At.

- intros r t k E G W;destruct(YkBb _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold YeHz;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End QcSn.

Module Qco9.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import List.
Import QQ QJ Qh4 Qnj Qqg Qafp QNZ QxZ QDW Qauz Q74 QqD.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qbyc Qbvw Qj8.
Import Qdhf QaVJ.
Definition YdgW:=Eval vm_compute in match Yb9D warm_body with Some n=>n|None=>0 end.
Definition key_fee:=Eval vm_compute in match Yb9D YWU with Some n=>n|None=>0 end.
Print YdgW.
Print key_fee.
Lemma warm_cost:Yb9D warm_body=Some YdgW /\ Yb9D YWU=Some key_fee.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YbOK awalk YbNH YbNG.
Lemma warming_alive {F} root(start:state 64 F)p n s:Yb9D p=Some n -> reached root start p s ->mapped s ->has_heap s ->YhV lean_rate s p n.
Proof.
unfold Yb9D;intros Q R M H;refine(YcfZ lean_rate YbNH YbNG[]YbOK root start(YeYk root start) (YeHM root start) (List.Forall_nil _) (YgYd root start)200%nat p[]n s Q R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Qco9.

Module Qdhg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QzC QaP Qbi Qa2s QbsO Qa2t Q4h QaU Qch QvI.
Import QaVJ.
Open Scope N_scope.
 
Import Q56 QcA1.
Import QcA2 QcA3.

Import QbRh Qco9 QNZ Qh4 Qdg3.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Theorem warm_live row:Ycj QG.entry_call start warm_body row ->
Ych lean_rate QG.entry_call start warm_loop(row+scan_cost(below(strlit "i")YadB)warm_body Qco9.YdgW(address_limit+1)).
Proof.
intro Body;refine(YdEt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact(YcXf)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st(proj1 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;unfold YadB in *;cbn[eval OPT_MMAP]in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yagu(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count start Counts _ Rx)as(n & H & Le).
exists(n2w(n+1));split;[unfold YadB;cbn[eval OPT_MMAP];pose proof(YazR x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
Theorem slots_live row:Ycj QG.entry_call start YWU row ->
Ych lean_rate QG.entry_call start YahQ(row+scan_cost(below(strlit "i")Ya6z)YWU Qco9.key_fee slot_room).
Proof.
intro Body;refine(YdEt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact(YcXe)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st(proj2 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;exact(Yagu(strlit "nkeys")YWU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count start Counts _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(YazR x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,Y9d,slot_room in *;lia].
Qed.
End Loops.
End Qdhg.

Module QdYm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qb09 Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qb0J.

Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.

Import Qb6W Qb6X Qb6Y QD0.
Import QbQ7 Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg QbL3.
Import QceN Qce8 Qb0M QbcM.
Import QbVz.
Import Qce9 Qcfa.
Import Qbov QbRg.
Import QdYk Qb0.
Theorem tx_frame_seed:Yjj YDV YDg ->YJF ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall row fin sys,reached QG.entry_call start Yd1 row ->
evaluate(Yd1,row)=(None,fin) ->reached Yd1 row Yar sys ->Ych YrH Yar sys(Yh guestFn_run_frames)joint_frames_total) /\
Ych YrH QG.entry_call start(Yh guestFn_set_delegation)QbcM.signer_flat).
Proof.
intros A C;refine(Yb9 _ _ _(YaI _ _(joint_frames_hold A C)(QbcM.signer_delegation(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k(R & D);split.
- exact R.
- intros y At My Hy;refine(YPG QbcM.YbT1 YrH y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QbRh Qcfb Qcfc.
Import Qcfd Qb7u QaBO QbQ8 Qco4.
Import Qb7J Qcfe.
 
Definition way_price loops c l p:=exit_price(YKK loops c)c(Ydb l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>
match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YKK Ydb.
Theorem way_table_ok loops c names:Ykr root start c ->YaaG root start loops ->forall l m,Yfq C root start(Ydb l) ->
way_table loops c l names=Some m ->Yfq C root start(Ydb m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as <-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(YLy C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as <- <- <-.
exact(Ycmv _ c(Ydb l)C root start(YNd root start loops c E L)E R p n W).
Qed.
End Table.


Definition sign_tx:list(mlstring*N):=(strlit "pre_alt_bn128_pairing_check",Qdhe.YdqH)::((strlit "state_restore",Qbvw.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y50)::Ydmy).

Lemma YkbT:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. rewrite QNZ.decl_modexp;reflexivity. Qed.

Lemma YkLA:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "state_restore"))=Some(Yh guestFn_state_restore).
Proof. vm_compute;reflexivity. Qed.
Definition pre_seed:list(mlstring*N):=(strlit "state_restore",QcSn.YdQI)::((strlit "pre_modexp",QNZ.modexp_paid)::(strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",QbcM.signer_flat)]).
Import QcQ QbVP Qco5.

Definition tail_tx:=(strlit "state_restore",Q4n.YRm)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yh7 tail_tx) []Yiv with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yh7 tail_tx) []Yiv=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Definition depth_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)pre_seed
[strlit "run_precompile";strlit "frame_prologue";strlit "frame_start";strlit "depth0_prepare";strlit "process_message"]with Some l=>l|None=>[]end.
Lemma depth_checked:way_table[] (Yh7 sign_tx)pre_seed[strlit "run_precompile";strlit "frame_prologue";strlit "frame_start";strlit "depth0_prepare";strlit "process_message"]=Some depth_rows.
Proof. vm_cast_no_check(eq_refl(Some depth_rows)). Qed.

Lemma tail_position:QbVR.stop_at 6%nat creation_body=Yiv.
Proof. reflexivity. Qed.
Definition creation_quote:=QbVR.prefix_quote 10%nat tail_fee(YKK[] (Yh7 sign_tx)) (Yh7 sign_tx) (Ydb depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yh7 sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import Qdhg QbVP.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Y6E p then true else Yacz p.
Definition live_fee(p:prog 64):=if warm_mark p then QaSb.YcFl+QvI.scan_cost(QvI.below(strlit "i")YadB)warm_body Qco9.YdgW(address_limit+1)
else if Y6E p then QaSb.YcBR+QvI.scan_cost(QvI.below(strlit "i")Ya6z)YWU Qco9.key_fee slot_room
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YKK tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yh7 sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YOa(row_price[] (Yh7 sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YI Y51+(Yakd+0)+exit_fee).
Import QbVQ Qcff Qcfg QcA8.
Definition small_entry:=Eval vm_compute in 1+(YI YbG+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+Y8d.
Import QbIH Qb7K.
Definition small_quote:=QbIH.surcharge YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows).
Import QcSd QaRr QaKY Qaw.
Definition first_op:=Qc1.fresh_tx_call.
Definition later_op:=YdF false.
Definition first_quote:=row_price[] (Yh7 sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YOa first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YOa(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 98000000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque QbIH.surcharge Yh7 YoU message_rows row_table way_table exit_price row_price row_quote YKK YeS tx_loops copy_price warm_price slots_price YaVt YaUB del_paid_price deep_quote.
Theorem both_local:Ybmu QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)QbcM.signer_flat ->
row_counts start ->YaaG QG.entry_call start tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
Ych YrH QG.entry_call start(Yh guestFn_state_restore)QcSn.YdQI ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->

Ych YrH QG.entry_call start Y7D del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->Ych YrH Yar x(Yh guestFn_run_frames)joint_frames_total ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga credit_rate x Yar(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Restore Quick Merge Sweep x Rx Mx Hx Destroy Frames d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(Yfu _ _ _ _ Qdhe.YilL));vm_compute;reflexivity|].
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb pre_seed))by exact(Y38 _ _ _ _ _ _ _ YkLA(YoE _ _ _ _ _ _ _ Rx Restore) (Y38 _ _ _ _ _ _ _ YkbT(QdYl.Yiuz Yar x) (Y38 _ _ _ _ _ _ _ YcNt Frames(Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)pre_seed depth_rows Seed depth_checked)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb create_rows)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb pre_rows)400%nat YrH Yar x(YNd Yar x tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(vm_compute;reflexivity)Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Ybmu Yar x).
{ intros pp uu h rr;exact(Hot pp uu h(Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(QbIH.surcharge_ok YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ych credit_rate Yar x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YPG YrH credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(YeSp credit_rate Yar x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import QbL3.
Definition both_rate:=credit_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yh7 YoU)both_iteration_rows Yd1 with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:YOa(row_price[] (Yh7 YoU)both_iteration_rows Yd1)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ycg QG.entry_call start)YoU ->Ych both_rate QG.entry_call start Yar small_flat ->
Ych both_rate QG.entry_call start Yd1 both_iteration_flat.
Proof.
intros G P;refine(Yatu both_rate QG.entry_call start[] (Yh7 YoU)both_iteration_rows Yd1 both_iteration_flat(YIu _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Y38 _ _ _ _ _ _ _ YcNB P(Y38 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yakm _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(YPG decode_rate both_rate _ _ _ _ _ Ms Hs(Qbvl.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.


Print both_iteration_flat.
End QdYm.

Module Qdhh.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaRr QcSe.
Import QGl QbMt.
Import Qh4 QiJ Qbvl.
Lemma discounted C D a b ov p q r i j k:
D<=C ->q+400<=p ->
i+D*q<=a+D*p ->j+C*r<=b+C*q ->k=ov+i+j ->
k+C*r<=ov+a+b-(C-D)*400+C*p.
Proof. intros CD Grow I J Eq;pose proof(N.mul_le_mono_l _ _(C-D)Grow);nia. Qed.

 
Definition row_fee C b:=Yb1R+transaction_paid+b-(C-decode_rate)*400.
Lemma row_paid {F} (start st u:state 64 F)C b:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yd1 st ->evaluate(Yd1,st)=(None,u) ->
has_heap st ->decode_rate<=C ->Ych C Yd1 st Yar b ->
Yga C st Yd1(row_fee C b).
Proof.
intros M B U P At Run Hs CD Pay r t k E Nt W.
rewrite Run in E;injection E as <- <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ybtj start st 0 M B U P(N.le_0_l _)At)as(h & fp & sp & Ptr & Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low & High & _);change(Yo st h)in Ph.
destruct(YbEt st u k(proj1 Ms)Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & Dw & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & Jw & To & Sum).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Yau9 decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1 & (H1 & _) & (_ & Top & _) & Grow1 & _).
assert(Hd:has_heap decode)by(unfold has_heap;rewrite G1;exact Hs).
destruct(Qbvl.transaction_ok _ _ decode(reached_root _ _)Md Hd _ _ _ Dec ltac:(discriminate)Dw)as(X & Y).
assert(He:has_heap entry)by(unfold has_heap;rewrite G2;exact(Y eq_refl)).
destruct(Pay entry To(path_mapped _ _ _ _ Ms To)He _ _ _ Tx ltac:(discriminate)Jw)as(A & Z).
split;[|intros _;unfold has_heap;rewrite G3;exact(Z eq_refl)].
cbn[owed resumes]in X,A|-*.
unfold room in X,A|-*;rewrite G1 in X;rewrite G2 in A;rewrite G3.
apply(discounted C decode_rate transaction_paid b Yb1R(room st)(room dend)(room z)d j k CD);[|exact X|exact A|exact Sum].
change(w2n h1<=w2n Yy)in Top.
rewrite(YD9 st h Ph ltac:(lia)),(YD9 dend h1 H1 Top);lia.
Qed.
Print decode_rate.
End Qdhh.

Module Qcfj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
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
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Import QbkA.
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qb09 Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Import Q0K QaSb Q70 Qbhg QbsW.
Import QbES Qb0J.
Import QbL2 Qb6V QbVr QRM.
Import QbQS QbBx QiJ Qa2v Q5l Qws.
Import Qb6W Qb6X Qb6Y QD0.
Import QbQ7 Qb6Z Q6k.
Import Qbvl QaaI Qbvn QbVs QJv QKE QUg.
Import QceN Qce8 Qb0M.
Import Qce9 Qcfa.
Import Qbov QbRg.
Import QbRh Qcfb Qcfc.
Import Qcfd Qb7u QaBO QbQ8 Qco4.
Import Qb7J Qcfe.
Import Qdhg QbVP.
Import QbVQ Qcff Qcfg QcA8.
Import QbL3.
Import QdYm QcSl Qb7K QcSf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdC QcB QaKY Qgl.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.



Definition row_fee:=Eval vm_compute in Qdhh.row_fee both_rate small_flat.
Print row_fee.
Theorem warm_tx_paid(Scan:Qbyl.YddB):Yjj YDV YDg ->YJF ->normal_rows both_rate row_fee.
Proof.
intros G Bl;
assert(D:Ydrn)by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).

refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _(YaI _ _ Yh1 Ydh)YgnG) (YgK0 Ydh Yf7))(YaI _ _(YbEI G Bl)(YaI _ _ covered_row_counts(YaI _ _(YaI _ _ covered_receipt(YaI _ _ Qbvw.state_restore_covered Qco5.Yhg6))(YaI _ _(transaction_merge_work Ydh Yf7)(YaI _ _(low_heap_at Scan Ydh Yf7 YrH ltac:(vm_compute;discriminate))(YaI _ _(YaI _ _(Yfe0 Ydh Yf7)D)(YaI _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k((((Setup & Facts) & Destroy) & Log) & (L & _) & Counts & (Receipt & Undo & Quick) & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold start_setup in Setup;pose proof(Yad _ _ _ Setup)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros row fin Site Run Map Heap.
assert(InnerL:List.Forall(Ycg Yd1 row)YoU).
{ refine(List.Forall_impl _ _ L);intros a;exact(YaHA _ _ _ _ Site a). }
assert(Pay:Ych both_rate Yd1 row Yar small_flat).
{ intros x Seen Mx Hx;pose proof(Yn _ _ _ _ _ _ Site Seen)as Rx;refine(YfVg credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M(Yf8q _ M B U P) (fun x R=>YcNm _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(tx_loops_ok _ M Counts Dels L Log)Receipt Undo(QcSn.YkBc _ _ k Setup M)Quick Merge Sweep x Rx Mx Hx(Destroy x Rx) (Frames row fin x Site Run Seen)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j). }
exact(Qdhh.row_paid _ row fin both_rate small_flat M B U P Site Run Heap ltac:(vm_compute;discriminate)Pay).
Qed.
End Qcfj.

Module QdYn.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.

Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import Qa7O Qa3C QrZ Qb2 QaB Qb0 Qbk QaU Qax QcG Qd8 QcI Qdg Qct Qab Qaa QG QN QT QJ Qaf QQ QaS Qai QbG Qiw QOd Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcSg Qdm Qagm Qgo QaN.
Import Qcfh.

Theorem YjnW input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
~QbVS.Ycbd start ->reached QG.entry_call start YeU s ->YaG 2749148992(globals s).
Proof.
intros D start M U P Large At;pose proof(proj1 M)as C.
destruct hit_checks as(T & I & O & Closed & Check & X & Off).
destruct(Yft _ _ _ T _ _ _ _ C I O At)as(q & b & Mark & R & Path).
pose proof(Yc9 YLb _ _ _ _ C R Mark)as Z;rewrite YcIx in Z;destruct Z as[<-|[]].
pose proof(YN _ _ C _ _ R)as Cb.
refine(Yo8 YbJK YaW b s YeU 2749148992 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & u & E & Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaT _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(Yk3,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;
destruct(YX8 b _ Yk9 Cb Run)as(ls & rv & fin & Done & Eq & Reach & _)end.
assert(Root:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction) (set_locals ls(dec_clock b))).
2:{ destruct(QbVS.journal_floor input ctxt s0 k _ 0 D Root(N.le_0_l _)U P b R)as[_[Small|Big]];[contradiction|exact Big]. }
eapply Yn;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End QdYn.

Module QdYo.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.

Import Qb2 QaB.
Import Qcfh QaS QaRr.
Import QbMt Qdhb.
Import QcA9 QcBb Qb7L.
Import QdYn.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop,
(forall s,YcHX start s ->I s 400000000) /\
(forall s t fuel,YcHX start s -> I s fuel ->
reached QG.entry_call start Yd1(dec_clock s) ->
evaluate(Yd1,dec_clock s)=(None,t) ->
2<=clock t ->exists used,used<=16777216 /\ used<=fuel /\ debit(dec_clock s)used /\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*7178+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
Ych C QG.entry_call start Yd1 flat ->
(forall s u,reached QG.entry_call start Yd1 s ->mapped s ->has_heap s ->
u<=16777216 ->debit s u ->Yga C s Yd1(fixed+rate*u)) ->
live_debits start debit -> ~QbVS.Ycbd start ->Ych C QG.entry_call start YeU(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I & Init & Advance)Large s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(YhmJ C QG.entry_call start tx_guard Yd1
(fun st j=>(clock st<2 /\ j=flat) \/ exists left,I st left /\ j=credit st left))
with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X & Heap);
[|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_ & ->)|(? & _ & ->)];unfold credit;lia].
exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- pose proof(YgZl _ _ Step)as T.
destruct Inv as[(Bad & _)|(left & Inv & ->)];[lia|].
change(YI(While tx_guard Yd1))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+ exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+ destruct(Advance _ _ _ Visit Inv Row Step Live)as(a & Limit & Paid & Debit & Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YI(While tx_guard Yd1))with 4 in X.
destruct(YjnW input ctxt s0 k s D Ms U P Large At)as(hp & Ph & Low & High).
assert(Bound:heap_rank s<=7178).
{ unfold heap_rank,row_bytes;rewrite(Ybsu s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2749148992)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in *;nia|exact Heap].
Qed.
End QdYo.

Module Qdhi.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Import Qa5 QdG QaRr QbLS QiJ Qh4 QaS Qp3 Qaw.
Open Scope N_scope.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QnC Qae.

Import Qb2 QaB.
Import Qcfh QaS QaRr.
Import QbMt.
Import QcA9 QcBb Qb7L.
Import QdYo Qgi Qgl QhM Qau QdC QcB.
Definition normal_rows C b :=covered_starts(fun _ _ s0 k=>
forall s t,reached QG.entry_call(set_clock k s0)Yd1 s ->
evaluate(Yd1,s)=(None,t) ->mapped s ->has_heap s ->Yga C s Yd1 b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:
covered_starts(fun _ _ s0 k=>Ych C QG.entry_call(set_clock k s0)Yd1 flat) ->
normal_rows C fixed ->
covered_starts(fun _ _ s0 k=> ~QbVS.Ycbd(set_clock k s0) ->Ych C QG.entry_call(set_clock k s0)YeU(4+calm_price flat fixed)).
Proof.
intros A B;refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ A B)))).
intros input ctxt s0 k(D & Facts & Flat & Small)Large.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Qau.Yad _ _ _ D)as Base.
destruct(YhG(set_clock k s0)M Base(YhK _(proj1 M)Sites))as(U & P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(Yd1,s)=(None,t))
D M Base U P Flat _ _ Large).
- intros s u Site Ms H _(t & Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qdhi.

Module QcSo.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Import QaBN QbIs QaOT.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qa7I.
Import QjV Qgi Qgl QmQ QrN Qqf QbEO.
Import Qbvg.


Import Qb7F.

Import Qb7G.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some Qb7B.headers_price else if(bool_decide(f=strlit "header_hash") || bool_decide(f=strlit "validate_header"))%bool then YaZ enc_table f else if bool_decide(f=strlit "nodedb_build")then Some returning_price else Ybn7 f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init"))
then Some(0,[f])else option_map Y4v(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Ybim si ph eb f.
 
Definition fast_attempt_rest:N:=Eval vm_compute in match fine_open_quote fast_phase_open(Yh guestFn_run_attempt)with Some(k,_)=>k|None=>0 end.
Print fast_attempt_rest.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YU1(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yaew;
intros t[= <-];unfold open_value,fast_pending,Ybim;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:YdL(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YcQi _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start:
@Ycj F root start(Yh guestFn_nodedb_build)returning_price ->
@Ykr F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Yfu;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;pose proof(Qb7B.headers_work F)as H;rewrite Qb7B.headers_checked in H;exact H. }

destruct((bool_decide(f=strlit "header_hash") || bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Yfu;exact(YcPg F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _ <- _;exact Db. }
intro H;apply Yfu;exact(Yedk F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:
Ycj root start(Yh guestFn_nodedb_build)returning_price ->
Ycj root start YRp vh ->
Ycj root start(Yh guestFn_state_init)si ->
Ycj root start(Yh guestFn_payload_header)ph ->
Ycj root start(Yh guestFn_execute_block)eb ->
Ycj root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(YSo root start _(fast_phase_prices vh si ph eb)_ _ _(YVN _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S & P & E & V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _ <- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _ <- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End QcSo.

Module QdYp.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import Qbi Qbz QcAL Qabq Qbjj Qaa.
Definition stage(p:prog 64):=match p with Seq a _=>Ybsl a|_=>false end.
Lemma Yj6v:
forallb(YaE stage outside_hash)(functions guestAst)=true /\
YeS(fun p=>negb(separated stage outside_hash p))QG.entry_call=[] /\
forallb(cut_entry stage Ybsl(fun _=>true))(functions guestAst)=true /\
Ye0 stage Ybsl(fun _=>true)QG.entry_call=true /\
YeS stage QG.entry_call=[Yddx] /\ no_hash YbAs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yjza {F}(start head u:state 64 F):
code start=Yi ->reached QG.entry_call start Yddx head ->
reached QG.entry_call start Y9u u ->reached Y9u head Y9u u.
Proof.
intros C Seed At;destruct Yj6v as(Closed & Static & Check & Init & Sites & Tail).
destruct(Yft _ _ _ Check _ _ _ _ C Init(eq_refl:Ye0 stage Ybsl(fun _=>true)Y9u=false)At)as(q & b & Mark & Seek & Next).
pose proof(Yc9 stage _ _ _ _ C Seek Mark)as Z;rewrite Sites in Z;destruct Z as[<-|[]].
pose proof(YaeN _ _ Closed QG.entry_call start Yddx head b C Static eq_refl Seed Seek)as ->.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(a & x & Child & Visit)];[discriminate Bad|].
change(child_run(Seq Y9u YbAs)b a x)in Child.
pose proof(Ye5 _ _ _ _(YN _ _ C _ _ Seek)Child)as Ca.
inversion Child;subst;[exact Visit|].
pose proof(YaT _ _ hash_exclusions _ _ _ _ Ca Tail Visit)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
End QdYp.

Module QbRi.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qaw QbP Qaf.
Import Qbi Q9K Qa8 Qu1.
Import Parameters SourceSemantics.
Import Qau Qcpx QcBG QaZw QoM QkY Qjv Qs0 QG.
Local Opaque Yi evaluate Yh.
Import QcS Qdx QaH QiJ Qh4 Qae.
Import panProps.
Import Qaa Qab Qex Qa0C Qa4T Qa2u.
Open Scope N_scope.
Import QdYp QcAL QcRC Qabq Qbjj QU Qd3 Qdz Qb3 Qay Qa5.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n /\Ya s(strlit "i")(n2w j).
Lemma Ygrr {F} (s t:state 64 F)n j w r:
n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->
eval s(Yakz "ntx")=Some(ValWord w)->w<>n2w 0 ->
evaluate(YbvU Transactions,dec_clock s)=(r,t)->(r=None \/ r=Some panSem.Continue)->
j<n /\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yasq s _ j n w Le Cap Is Ns G V)|].
pose proof(YhS(strlit "i")(YbvU Transactions)1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhS(strlit "ntx")(YbvU Transactions)0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma Yce3 {F} (head s:state 64 F)n:
mapped head ->n<=2^32 ->count n head ->reached Y9u head Y9u s ->count n s.
Proof.
intros M Cap Seed R.
set(g:=Yakz "ntx"). set(b:=YbvU Transactions).
change(reached(While g b)head Y9u s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b /\count n v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> & Ns & j & Le & Is)|Ex];[|right;exact(YDk _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/ _,G:eval _ g=Some(ValWord ?w),V:?w<>_ |- _ =>
destruct(Ygrr _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L & H & J);split;[exact H|exists(j+1);split;[lia|exact J]]end. }
destruct(I _ _ R)as[(_ & Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.

Definition funded {F} (start:state 64 F):=exists head n,
reached QG.entry_call start Yddx head /\count n head /\ n<=7864320.
Definition fee:=YI Y9u+(YI Y9u+Yb9L)*7864320.
Theorem YlEl {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->funded start ->
Ycj QG.entry_call start Y9u fee.
Proof.
intros M Base(head & n & Site & Init & Bound)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(Yce3 head s n(path_mapped _ _ _ _ M Site)Cap Init(Yjza _ _ _(proj1 M)Site At))as(Ns & j & Le & I).
set(g:=Yakz "ntx"). set(b:=YbvU Transactions).
unfold fee;eapply N.le_trans.
- refine(YnI YI g b(fun x l=>reached QG.entry_call start Y9u x /\
Ya x(strlit "ntx")(n2w n) /\exists i,i<=n /\l=n-i /\Ya x(strlit "i")(n2w i))
Yb9L _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here & Nw & i & Lt & -> & Ix)G V L Step NT;split.
+ intros h H;exact(YgYR F(dec_clock x) (path_mapped _ _ _ _ M Here) (YhkS start x M Base Here)z y h Step NT H).
+ assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i /\reached QG.entry_call start Y9u y /\
Ya y(strlit "ntx")(n2w n) /\exists j,j<=n /\m=n-j /\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(Ygrr x y n i w z Cap Lt Nw Ix G V Step Active)as(D & N1 & I1).
exists(n-(i+1));split;[lia|split].
- change Y9u with(While g b)in *;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yasq x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QbRi.

Module QdYq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qbmw Qbyd.

Import Qcn9 Qcek.
Import Qnj Qbve Qa4T.
Definition Ygk7 lo k:row:=(strlit "ceil_log2",([(lo,8)],(200,(k,3)))).
Lemma Yjxo F lo d:lo<=8 ->d<=3 ->(d=0 \/ (d=1 /\2<=lo) \/ (d=2 /\3<=lo) \/ (d=3 /\5<=lo)) ->row_fine F(Ygk7 lo d).
Proof.
intros Low High D.
refine(YbOV F(strlit "ceil_log2") [(lo,8)]200(d,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(lo,8)(w2n n))in B;apply YaOM in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i & Le & -> & Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with |- match ?x with Some _=>_ |None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yv4 in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as <-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
- assert(Gd:d<=i).
{ apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_ge in G.
assert(C:i=0 \/ i=1 \/ i=2 \/ i=3)by lia.
destruct C as[->|[->|[->| ->]]];vm_compute in Shf;injection Shf as <-;
[change(w2n n<=1)in G|change(w2n n<=2)in G|change(w2n n<=4)in G|change(w2n n<=8)in G];lia. }
lwalk;spend X;apply R;[unfold after in *;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QdYq.

Module Qdhj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 Qyy.


Import QbEL Qyy Qas3 QaP Qdn Qb6 QqD.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition rng:=(N*N)%type.
Definition top:rng:=(0,18446744073709551615).
 
Definition inside(a:rng) (n:N):Prop:=if fst a<=?snd a then fst a<=n /\n<=snd a else fst a<=n \/n<=snd a.
Definition ranged(a:rng) (v:panSem.v 64):Prop:=match v with panSem.Val(Word w)=>inside a(w2n w)|_=>True end.
Definition flat(a:rng):rng:=if fst a<=?snd a then a else top.
Definition renv:=list(mlstring*rng).
Fixpoint rassoc(x:mlstring) (l:renv):option rng:=match l with[]=>None|(y,a)::r=>if Yic x y then Some a else rassoc x r end.
Fixpoint rdrop(x:mlstring) (l:renv):renv:=match l with[]=>[]|(y,a)::r=>if Yic x y then rdrop x r else(y,a)::rdrop x r end.
Definition setr x a(l:renv):renv:=(x,a)::rdrop x l.
Definition half:N:=9223372036854775808.
Definition join_rng(a b:rng):rng:=let x:=(N.min(fst a) (fst b),N.max(snd a) (snd b))in
if andb(fst a<=?snd a) (fst b<=?snd b)then if andb(snd a<?half) (half<=?fst b)then(fst b,snd a)else if andb(snd b<?half) (half<=?fst a)then(fst a,snd b)else x
else if fst a<=?snd a then if snd a<?half then if N.max(snd a) (snd b)<?fst b then(fst b,N.max(snd a) (snd b))else top else if half<=?fst a then if snd b<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd b)else top else top
else if fst b<=?snd b then if snd b<?half then if N.max(snd a) (snd b)<?fst a then(fst a,N.max(snd a) (snd b))else top else if half<=?fst b then if snd a<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd a)else top else top
else if N.max(snd a) (snd b)<?N.min(fst a) (fst b)then x else top.
Fixpoint hull(l m:renv):renv:=match l with[]=>[]|(x,a)::r=>match rassoc x m with Some b=>(x,join_rng a b)::hull r m|None=>hull r m end end.
Definition join(o p:option renv):option renv:=match o,p with None,x|x,None=>x|Some l,Some m=>Some(hull l m)end.
Definition join_ret(o p:option rng):option rng:=match o,p with None,x|x,None=>x|Some a,Some b=>Some(join_rng a b)end.

Definition lower_of(a b:rng):option bool:=if snd a<?fst b then Some true else if snd b<=?fst a then Some false else None.
Definition equal_of(a b:rng):option bool:=if andb(fst a=?snd a) (andb(fst b=?snd b) (fst a=?fst b))then Some true else if orb(snd a<?fst b) (snd b<?fst a)then Some false else None.
Definition decide_cmp(c:asm.cmp) (a b:rng):option bool:=match c with
| asm.Equal=>equal_of a b | asm.NotEqual=>option_map negb(equal_of a b)
| asm.Lower=>lower_of a b | asm.NotLower=>option_map negb(lower_of a b)
| asm.Less=>if andb(snd a<?half) (snd b<?half)then lower_of a b else None
| asm.NotLess=>if andb(snd a<?half) (snd b<?half)then option_map negb(lower_of a b)else None
| _=>None end.
Fixpoint range(l:renv) (e:exp 64):rng:=match e with
| panLang.Const c=>(w2n c,w2n c)
| Var Local x=>match rassoc x l with Some a=>a|None=>top end
| LoadByte _=>(0,255)
| Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top
| Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top
| Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in(0,N.min(snd x) (snd y))
| Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top
| Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top
| Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end
| panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x)
| panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x*2^fst y,snd x*2^snd y)else top
| _=>top end.
 
Definition cut_lower(t:bool) (a b:rng):rng*rng:=if t then((fst a,N.min(snd a) (snd b-1)),(N.max(fst b) (fst a+1),snd b))
else((N.max(fst a) (fst b),snd a),(fst b,N.min(snd b) (snd a))).
Definition cut_equal(t:bool) (a b:rng):rng*rng:=if t then let c:=(N.max(fst a) (fst b),N.min(snd a) (snd b))in(c,c)
else if fst b=?snd b then((if fst a=?fst b then fst a+1 else fst a,if snd a=?fst b then snd a-1 else snd a),b)else(a,b).
Definition cut(c:asm.cmp) (t:bool) (a b:rng):rng*rng:=match c with
| asm.Equal=>cut_equal t a b | asm.NotEqual=>cut_equal(negb t)a b
| asm.Lower=>cut_lower t a b | asm.NotLower=>cut_lower(negb t)a b
| asm.Less=>if andb(snd a<?half) (snd b<?half)then cut_lower t a b else(a,b)
| asm.NotLess=>if andb(snd a<?half) (snd b<?half)then cut_lower(negb t)a b else(a,b)
| _=>(a,b)end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l
| panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in
setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l
|_=>l end.
 
Definition below_half(a:rng):rng:=if fst a<=?snd a then(fst a,N.min(snd a) (half-1))else if half<=?fst a then(0,N.min(snd a) (half-1))else(0,half-1).
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with
| Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in
if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l
else learn a x(learn b y l) | _=>l end.

 
Lemma inside_of a n:fst a<=n<=snd a ->inside a n.
Proof. intro H;unfold inside;destruct(N.leb_spec(fst a) (snd a));lia. Qed.
Lemma top_all v:ranged top v.
Proof. destruct v as[[w]|?|? ?];cbn;try exact I;pose proof(Ymv w)as B;unfold wrap in B;unfold inside,top;cbn;split;[apply N.le_0_l|lia]. Qed.
Lemma flat_inside a(w:word 64):inside a(w2n w) ->fst(flat a)<=w2n w<=snd(flat a).
Proof.
pose proof(Ymv w)as B;unfold wrap in B;unfold inside,flat;destruct(N.leb_spec(fst a) (snd a));[exact(fun H=>H)|intros _;unfold top;cbn[fst snd];lia].
Qed.
Ltac cases_of:=repeat match goal with |- context[N.leb ?a ?b]=>destruct(N.leb_spec a b)|H:context[N.leb ?a ?b] |- _=>destruct(N.leb_spec a b)
| |- context[N.ltb ?a ?b]=>destruct(N.ltb_spec a b);cbn[andb fst snd]end.
Lemma join_left a b v:ranged a v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ymv w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in *;try lia;cases_of;lia.
Qed.
Lemma join_right a b v:ranged b v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ymv w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in *;try lia;cases_of;lia.
Qed.
Lemma rassoc_drop x l y:rassoc y(rdrop x l)=if Yic x y then None else rassoc y l.
Proof.
induction l as[|[z a]r IH];cbn[rassoc rdrop];[destruct(Yic x y);reflexivity|].
destruct(YfA x z)as[->|D];cbn[rassoc].
- rewrite IH;destruct(YfA z y)as[->|E];[reflexivity|destruct(YfA y z);congruence].
- rewrite IH;destruct(YfA y z)as[->|E];[destruct(YfA x z);congruence|reflexivity].
Qed.
Lemma lower_of_sound a b x y t:lower_of a b=Some t ->fst a<=x<=snd a ->fst b<=y<=snd b ->(x<?y)=t.
Proof.
unfold lower_of;intros H A B;destruct(N.ltb_spec(snd a) (fst b));[injection H as <-;apply N.ltb_lt;lia|].
destruct(N.leb_spec(snd b) (fst a));[injection H as <-;apply N.ltb_ge;lia|discriminate H].
Qed.
Lemma equal_of_sound a b(x y:word 64)t:equal_of a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->bool_decide(x=y)=t.
Proof.
unfold equal_of;intros H A B;destruct(andb _ _)eqn:E.
- injection H as <-;apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3];apply N.eqb_eq in E1,E2,E3.
apply bool_decide_spec;rewrite <-(n2w_w2n x),<-(n2w_w2n y);f_equal;lia.
- destruct(orb _ _)eqn:O;[injection H as <-|discriminate H];destruct(bool_decide(x=y))eqn:Q;[|reflexivity].
apply bool_decide_spec in Q;subst y;apply orb_true_iff in O as[O|O];apply N.ltb_lt in O;lia.
Qed.
Lemma less_small(x y:word 64):w2n x<half ->w2n y<half ->word_lt x y=(w2n x<?w2n y).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n x));[lia|];destruct(N.leb_spec half(w2n y));[lia|].
destruct(N.ltb_spec(w2n x) (w2n y));[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Lemma decide_sound c a b(x y:word 64)t:decide_cmp c a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->word_cmp c x y=t.
Proof.
intros H A B;destruct c;cbn[decide_cmp]in H;cbn[word_cmp];try discriminate H.
- exact(equal_of_sound a b x y t H A B).
- rewrite YqS;exact(lower_of_sound a b _ _ t H A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(lower_of_sound a b _ _ t H A B).
- destruct(equal_of a b)as[u|]eqn:Q;[|discriminate H];injection H as <-;f_equal;exact(equal_of_sound a b x y u Q A B).
- destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as <-;f_equal;rewrite YqS;exact(lower_of_sound a b _ _ u Q A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as <-;f_equal;rewrite less_small by lia;exact(lower_of_sound a b _ _ u Q A B).
Qed.
Lemma cut_lower_sound t a b x y:(x<?y)=t ->fst a<=x<=snd a ->fst b<=y<=snd b ->
let '(p,q):=cut_lower t a b in(fst p<=x<=snd p) /\(fst q<=y<=snd q).
Proof. intros H A B;destruct t;cbn;[apply N.ltb_lt in H|apply N.ltb_ge in H];split;split;lia. Qed.
Lemma cut_equal_sound t a b(x y:word 64):bool_decide(x=y)=t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->
let '(p,q):=cut_equal t a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros H A B;destruct t;cbn.
- apply bool_decide_spec in H;subst y;split;split;lia.
- assert(D:w2n x<>w2n y).
{ intro E;assert(x=y)as -> by(rewrite <-(n2w_w2n x),<-(n2w_w2n y),E;reflexivity).
rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. }
destruct(N.eqb_spec(fst b) (snd b))as[E|E];cbn;[|split;assumption].
destruct(N.eqb_spec(fst a) (fst b)),(N.eqb_spec(snd a) (fst b));split;split;lia.
Qed.
Lemma cut_sound c a b(x y:word 64):fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->
let '(p,q):=cut c(word_cmp c x y)a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros A B;destruct c;cbn[cut word_cmp];rewrite ?Bool.negb_involutive;try(split;assumption).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YqS;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite YqS;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
Qed.
Lemma and_below(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))<=N.min(w2n x) (w2n y).
Proof.
assert(L:forall a b:word 64,w2n(word_and a b)<=w2n a).
{ intros a b;rewrite YcHv;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
assert(R:forall a b:word 64,w2n(word_and a b)<=w2n b).
{ intros a b;rewrite YcHv;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
apply N.min_glb;[apply L|];eapply N.le_trans;[apply R|apply L].
Qed.
Section States.
Context {F:Type}.
Definition knows(s:state 64 F) (l:renv):=forall x a u,rassoc x l=Some a ->FLOOKUP(locals s)x=Some u ->ranged a u.
Lemma lor_below x y k:x<2^k ->y<2^k ->N.lor x y<2^k.
Proof.
intros X Y;assert(H:N.lor x y=N.lor x y mod 2^k).
{ apply N.bits_inj;intro n;destruct(N.ltb_spec n k)as[L|L];[rewrite N.mod_pow2_bits_low by exact L;reflexivity|rewrite N.mod_pow2_bits_high by exact L].
rewrite N.lor_spec,<-(N.mod_small x(2^k)X),<-(N.mod_small y(2^k)Y),!N.mod_pow2_bits_high by exact L;reflexivity. }
rewrite H;apply N.mod_lt,N.pow_nonzero;lia.
Qed.
Lemma lsl_value(x:word 64)k:k<64 ->w2n(word_lsl x k)=(w2n x*2^k)mod wrap.
Proof.
intros L;unfold word_lsl;destruct(N.ltb_spec(dimindex 64-1)k)as[G|_];[change(63<k)in G;lia|].
rewrite w2n_n2w;reflexivity.
Qed.
Lemma or_below(x y:word 64)a b:w2n x<=a ->w2n y<=b ->w2n(word_or x(word_or y(n2w 0)))<=2^N.max(N.size a) (N.size b)-1.
Proof.
intros A B;assert(Z:w2n(word_or y(n2w 0:word 64))=w2n y).
{ unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity. }
unfold word_or at 1;rewrite Z,w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
assert(H:N.lor(w2n x) (w2n y)<2^N.max(N.size a) (N.size b)).
{ apply lor_below;eapply N.le_lt_trans.
1:exact A. 2:exact B. all:eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]. }
lia.
Qed.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as <-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as <-.
pose proof(Yche b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E;
(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;
cbn in E;injection E as <-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in *;set(q:=flat(range l b))in *.
+ destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+ destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+ unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
+ destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply or_below;lia.
- destruct op;destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E.
cbn in E;injection E as <-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in *;set(q:=flat(range l b))in *.
destruct(N.ltb_spec(snd p*snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];unfold word_mul;rewrite w2n_n2w.
assert(w2n x*w2n y<=snd p*snd q)by(apply N.mul_le_mono;lia);assert(fst p*fst q<=w2n x*w2n y)by(apply N.mul_le_mono;lia).
change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
- cbn[eval]in E;destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as <-;unfold ranged in IA,IB;apply flat_inside in IA,IB.
destruct(decide_cmp c _ _)as[t|]eqn:D;[rewrite(decide_sound c _ _ x y t D IA IB);destruct t|destruct(word_cmp c x y)];vm_compute;(split||left);intro;discriminate.
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in *;set(q:=flat(range l b))in *;
unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as <-.
+ destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^fst q<=2^w2n y)by(apply N.pow_le_mono_r;lia).
assert(fst p*2^fst q<=w2n x*2^w2n y)by(apply N.mul_le_mono;lia).
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+ destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
* replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
* split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
Qed.
Lemma knows_set(s:state 64 F)l x a v:knows s l ->ranged a v ->knows(set_var x v s) (setr x a l).
Proof.
intros K A y b u;unfold setr;cbn[rassoc set_var set_locals locals];rewrite FLOOKUP_UPDATE,rassoc_drop.
destruct(YfA y x)as[->|D].
- intros[= <-]E;destruct(decide(x=x));congruence.
- destruct(YfA x y)as[Q|_];[congruence|];intros B E;destruct(decide(x=y));[congruence|exact(K y b u B E)].
Qed.
Lemma knows_put(s:state 64 F)l x a w:knows s l ->FLOOKUP(locals s)x=Some(ValWord w) ->inside a(w2n w) ->knows s(setr x a l).
Proof.
intros K E A y b u;unfold setr;cbn[rassoc];rewrite rassoc_drop.
destruct(YfA y x)as[->|D];[intros[= <-]Q;rewrite E in Q;injection Q as <-;exact A|].
destruct(YfA x y);[congruence|exact(K y b u)].
Qed.
Lemma knows_learn(s:state 64 F)l e a w:knows s l ->eval s e=Some(ValWord w) ->inside a(w2n w) ->knows s(learn e a l).
Proof.
intros K E A;destruct e as[|[]x| | | | | | | | | | |c e k| | |];try exact K.
- exact(knows_put s l x a w K E A).
- destruct c;try exact K;destruct e as[|[]x| | | | | | | | | | | | | |];try exact K;destruct k as[k| | | | | | | | | | | | | | |];try exact K.
cbn[learn];cbv zeta;pose proof(range_sound s l K(Var Local x))as R;cbn[eval]in E,R.
destruct(FLOOKUP(locals s)x)as[v|]eqn:X;[|discriminate E];specialize(R v eq_refl);destruct v as[[y]|?|? ?];try discriminate E.
unfold ranged in R;apply flat_inside in R,A;unfold wordLang.word_sh in E;cbv beta iota delta[ValWord]in E;destruct(andb(negb _)_);[discriminate E|];injection E as <-.
refine(knows_put s l x _ y K X(inside_of _ _ _));cbn[fst snd];rewrite w2n_lsr in A;set(o:=flat(range l(Var Local x)))in *.
pose proof(N.pow_nonzero 2(w2n k)ltac:(lia))as P;pose proof(N.div_mod(w2n y) (2^w2n k)P)as D;pose proof(N.mod_lt(w2n y) (2^w2n k)P).
set(z:=2^w2n k)in *;set(d:=w2n y/z)in *.
assert(fst(flat a)*z<=d*z)by(apply N.mul_le_mono_r;lia);assert(d*z<=snd(flat a)*z)by(apply N.mul_le_mono_r;lia);rewrite(N.mul_comm z d)in D;lia.
Qed.
Lemma below_half_sound a(x:word 64):inside a(w2n x) ->w2n x<half ->inside(below_half a) (w2n x).
Proof.
unfold below_half;intros A B;unfold inside in A;destruct a as[a0 a1];cbn[fst snd]in *;cases_of;cbn[fst snd];apply inside_of;cbn[fst snd];lia.
Qed.
Lemma refine_sound(s:state 64 F)l e w:knows s l ->eval s e=Some(ValWord w) ->knows s(refine e(negb(bool_decide(w=n2w 0)))l).
Proof.
intros K E;destruct e as[| | | | | | | | | | |c a b| | | |];try exact K;cbn[refine];cbn[eval]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(range_sound s l K a _ A)as IA;pose proof(range_sound s l K b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as <-;unfold ranged in IA,IB.
pose proof IA as IA0;apply flat_inside in IA,IB.
replace(negb(bool_decide _))with(word_cmp c x y).
- pose proof(cut_sound c _ _ x y IA IB)as C;destruct(cut c _ _ _)as[p q];destruct C as[C1 C2].
destruct(andb _(andb _ _))eqn:Neg;[|exact(knows_learn s _ a p x(knows_learn s l b q y K B(inside_of q _ C2))A(inside_of p _ C1))].
apply andb_true_iff in Neg as[N1 Neg];apply andb_true_iff in Neg as[N2 N3];destruct c;try discriminate N1;destruct b as[z| | | | | | | | | | | | | | |];try discriminate N3.
cbn[eval]in B;injection B as <-;apply N.eqb_eq in N3;apply negb_true_iff in N2;cbn[word_cmp]in N2.
refine(knows_learn s l a _ x K A(below_half_sound _ x IA0 _)).
rewrite word_lt_Zs in N2;unfold Zs in N2;rewrite N3 in N2;change(INT_MIN 64)with half in N2;destruct(N.leb_spec half(w2n x))as[G|G];[|exact G].
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ymv x)as Bx;unfold wrap,half in *;change(dimword 64)with 18446744073709551616 in *;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
Lemma hull_get l m x c:rassoc x(hull l m)=Some c ->exists a b,rassoc x l=Some a /\rassoc x m=Some b /\c=join_rng a b.
Proof.
induction l as[|[y a]r IH];cbn[hull rassoc];[discriminate|];destruct(rassoc y m)as[b|]eqn:M;cbn[rassoc];destruct(YfA x y)as[->|D].
- intros[= <-];exists a,b;auto.
- exact IH.
- intro H;destruct(IH H)as(? & ? & _ & Q & _);congruence.
- exact IH.
Qed.
Lemma knows_left s l m:knows s l ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a & b & A & _ & ->);apply join_left;exact(K x a u A E). Qed.
Lemma knows_right s l m:knows s m ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a & b & _ & B & ->);apply join_right;exact(K x b u B E). Qed.
Lemma knows_leave(t:state 64 F)l x old:knows t l ->knows(set_locals(res_var(locals t) (x,old))t) (rdrop x l).
Proof.
intros K y a u;rewrite rassoc_drop;cbn[set_locals locals];destruct(YfA x y)as[->|D];[discriminate|intros A E].
refine(K y a u A _);revert E;unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence.
Qed.
End States.

 
Local Arguments N.add : simpl never.
Local Arguments N.max : simpl never.
Record result2:={rc:N;rn:option renv;rb:option renv;rr:option rng}.
Ltac open_rc:=try match goal with |- ?a<=rc {|rc:=?x;rn:=_;rb:=_;rr:=_|}=>change(a<=x)end.
Definition row:=(mlstring*(list rng*(N*rng)))%type.
Definition fit(a p:rng):bool:=orb(andb(fst p<=?fst(flat a)) (snd(flat a)<=?snd p)) (andb(snd p<?fst p) (andb(snd a<?fst a) (andb(fst p<=?fst a) (snd a<=?snd p)))).
Fixpoint fits(args pats:list rng):bool:=match args,pats with[] ,[]=>true
| a::r,p::q=>andb(fit a p) (fits r q) | _,_=>false end.
Fixpoint row_of(T:list row)f args:option(N*rng):=match T with[]=>None
| (g,(pats,out))::r=>if andb(Yic f g) (fits args pats)then Some out else row_of r f args end.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=
let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>
let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with
| None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
| Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None
| Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Definition scoped x(c:N) (o:option result2):option result2:=match o with None=>None
| Some r=>Some {|rc:=c+rc r;rn:=option_map(rdrop x) (rn r);rb:=option_map(rdrop x) (rb r);rr:=rr r|} end.
Definition charged(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=rn r;rb:=rb r;rr:=rr r|} end.
Definition kept e q(l:renv):renv:=List.filter(fun a=>framed(fst a) (While e q))l.
 
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YI p in match p with
| panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
| Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
| Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
| Dec x _ e q=>scoped x c(price q(setr x(range l e)l))
| Seq a b=>match price a l with None=>None|Some r=>match rn r with
| None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
| Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end
| If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else
match price a(refine e true l),price b(refine e false l)with
| Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} | _,_=>None end
| While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>
match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end
| panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
| panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
| Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
| panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with
| None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
| Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
| Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
| _=>None end end
| DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end
| _=>None end.

 
Section Sound.
Variable F:Type.
Definition row_ok f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->
forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY |++ ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->
forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->
k<=fst out /\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Definition rows_ok:=forall f args out,T f args=Some out ->row_ok f args out.
Definition loops_ok:=forall e q n,X e q=Some n ->@Ycm F YI(While e q)n.
Definition meets(o:result2) (r:option(panSem.result 64)) (t:state 64 F) (k:N):Prop:=k<=rc o /\match r with
| None=>exists l,rn o=Some l /\knows t l
| Some panSem.Break=>exists l,rb o=Some l /\knows t l
| Some(panSem.Return v)=>exists a,rr o=Some a /\ranged a v
| Some panSem.Continue=>False | _=>True end.
Hypothesis Ts:rows_ok.
Hypothesis Xs:loops_ok.
Lemma join_l(s:state 64 F)o p l:o=Some l ->knows s l ->exists m,join o p=Some m /\knows s m.
Proof. intros -> K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply knows_left;exact K|reflexivity|exact K]. Qed.
Lemma join_r(s:state 64 F)o p l:p=Some l ->knows s l ->exists m,join o p=Some m /\knows s m.
Proof. intros -> K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply knows_right;exact K|reflexivity|exact K]. Qed.
Lemma ret_l o p a v:o=Some a ->ranged a v ->exists b,join_ret o p=Some b /\ranged b v.
Proof. intros -> K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply join_left;exact K|reflexivity|exact K]. Qed.
Lemma ret_r o p a v:p=Some a ->ranged a v ->exists b,join_ret o p=Some b /\ranged b v.
Proof. intros -> K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply join_right;exact K|reflexivity|exact K]. Qed.
Lemma filter_get(P:mlstring ->bool)l x:rassoc x(List.filter(fun a=>P(fst a))l)=if P x then rassoc x l else None.
Proof.
induction l as[|[y b]r IH];cbn[List.filter rassoc fst];[destruct(P x);reflexivity|].
destruct(P y)eqn:Q;cbn[rassoc];destruct(YfA x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:Ylp n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->
scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
Proof.
intros[Le Out]Lk Sc;cbn[scoped]in Sc;injection Sc as <-;split;cbn[rc rn rb rr];[lia|].
destruct r as[[]|];try exact Out;destruct Out as(l & E & K);rewrite E;eexists;split;[reflexivity|apply knows_leave;exact K|reflexivity|apply knows_leave;exact K].
Qed.
Lemma ranges_args(s:state 64 F)l es:knows s l ->forall vs,extra.OPT_MMAP(eval s)es=Some vs ->List.Forall2 ranged(List.map(range l)es)vs.
Proof.
intro K;induction es as[|e r IH];intros vs E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;constructor.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[w|];[|discriminate E];injection E as <-.
constructor;[exact(range_sound s l K e v V)|exact(IH w eq_refl)].
Qed.
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=n /\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as <- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=
let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>
let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with
| None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
| Some l'=>match next l' with None=>None
| Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YI(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YI(While e q))in *.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as <-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as <-;cbn;lia].
destruct(next _);[injection Q as <-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as <-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m & E1 & K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as <-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2 & E2 & K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite <-Ybn in W;destruct(YaQ YI q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YP _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaQ YI(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in *.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as <-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[YmW]in W;cbn beta iota in Out;try contradiction;
try solve[injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m & Em & Km);destruct(join_r u out _ m Em Km)as(m1 & E1 & K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as <-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2 & E2 & K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a & Ea & Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as <-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' & E' & K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as <-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+ destruct Oh as(m & Em & Km).
exfalso;exact(while_not_break _ _ _ _ E).
+ destruct Oh as(a & Ea & Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+ destruct Oh as(m & Em & Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YI(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];
cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as <-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QOO.YaSI _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybl x(While e p)Fr s t None E Logic.I). }
all:rewrite Ybn in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as <-;injection E as <- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(Dec x sh e p)+rc p0)by(injection Q as <-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as <- <-;pay W;done_with ltac:(exact I)].
rewrite <-Ybn in W;change(set_locals(locals s |+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaQ YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as <- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as <-;(destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;pay W;done_with ltac:(exact I)]);
(destruct(is_valid_value _ _ _ _);[|injection E as <- <-;pay W;done_with ltac:(exact I)]);injection E as <- <-;pay W;cbn[set_kvar].
+ done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+ done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as <-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as <- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as <-;assert(k=YI(panLang.Store d e))as -> by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as <- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as <- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as <- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as <-;assert(k=YI(StoreByte d e))as -> by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as <- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as <- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as <- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaQ YI p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YI(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as <-;open_rc;lia).
destruct ob as[ob|].
+ cbn beta iota in W;rewrite <-?Ybn,J in W;injection E as <- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m & Em & Km);
(destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as <-;cbn[rb rr];
[first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+ cbn beta iota in W;rewrite <-?Ybn,J in W;destruct(YaQ YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' & El & Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YP _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as <-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m & Em & Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YI(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as <-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as <-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as <-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as <- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite <-Ybn in W.
+ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaQ YI q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as <-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as <-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m & Em & Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+ assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaQ YI p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as <-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as <-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m & Em & Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as <-;injection E as <- <-;pay W;done_with ltac:(exists l;auto).
- unfold Yi4 in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YI(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as <-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls sh]]|]eqn:L;[|injection E as <- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as <- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as <- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as <- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as <-;
try(destruct(is_valid_value _ _ _ _);[|injection E as <- <-;pay W;split;[lia|exact I]]);injection E as <- <-;pay W;(split;[lia|cbn[rn rr]]);
(eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold Yi4 in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(DecCall x sh f args p)+n+rc p0)by(injection Q as <-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret']]|]eqn:L;[|injection E as <- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as <- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as <- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as <- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaQ YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as <- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YP _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as <-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as <- <-;done_with ltac:(exact I).
- injection Q as <-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;done_with ltac:(exact I)].
destruct(_ <=? _)%N;injection E as <- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as <-;injection E as <- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.

 
Definition known(m:Yoa) (T:list row)f args:option(N*rng):=match row_of T f args with Some r=>Some r
| None=>match YaZ m f with Some n=>Some(n,top)|None=>None end end.
Definition loop_price(m:Yoa)e q:=YdL(YaZ m) (While e q).
Definition body_price m T n p l:=price(known m T) (loop_price m)n p l.
 
Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(negb(List.existsb(Yic x)r)) (distinct r)end.


 
Definition sink T n(m:Yoa)f:Yoa:=match FLOOKUP Yi f with None=>m
| Some(ps,(p,_))=>match body_price m T n p[]with None=>m
| Some o=>match YaZ m f with Some old=>if rc o<?old then m |+ (f,rc o)else m|None=>m |+ (f,rc o)end end end.
Section Tables.
Variable F:Type.
Definition row_fine(a:row):=row_ok F(fst a) (fst(snd a)) (snd(snd a)).
Lemma fit_sound a p(c:word 64):fit a p=true ->inside a(w2n c) ->inside p(w2n c).
Proof.
unfold fit;intros H A;apply orb_true_iff in H as[H|H].
- apply andb_true_iff in H as[H0 H1];apply N.leb_le in H0,H1;pose proof(flat_inside a c A);apply inside_of;lia.
- apply andb_true_iff in H as[H0 H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3];apply N.ltb_lt in H0,H1;apply N.leb_le in H2,H3.
unfold inside in *;destruct(N.leb_spec(fst a) (snd a)),(N.leb_spec(fst p) (snd p));lia.
Qed.
Lemma fits_sound args pats vs:fits args pats=true ->List.Forall2 ranged args vs ->List.Forall2 ranged pats vs.
Proof.
revert args vs;induction pats as[|p q IH];intros[|a r]vs H V;cbn[fits]in H;try discriminate H;[exact V|].
apply andb_true_iff in H as[H H2];inversion V as[|? v ? w V0 Vr];subst.
constructor;[|exact(IH r w H2 Vr)];unfold ranged in *;destruct v as[[c]|?|? ?];try exact I;exact(fit_sound a p c H V0).
Qed.
Lemma known_ok m T:@Ydk F(YaZ m) ->List.Forall row_fine T ->rows_ok(known m T)F.
Proof.
intros Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;induction All as[|[g[pats o]]T' Hd _ IH];cbn[row_of]in Q;[discriminate Q|].
destruct(YfA f g)as[->|D];cbn[andb]in Q;[|exact(IH Q)].
destruct(fits args pats)eqn:Ft;[|exact(IH Q)];injection Q as ->.
intros ps body sh L s vs M Loc Sh V;exact(Hd ps body sh L s vs M Loc Sh(fits_sound _ _ _ Ft V)).
- destruct(YaZ m f)as[n|]eqn:P;[|discriminate H];injection H as <-.
intros ps body sh L s vs M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n L P s r t k M E Nt W)|intros v _;apply top_all].
Qed.
Lemma loop_ok m:@Ydk F(YaZ m) ->loops_ok(loop_price m)F.
Proof. intros Env e q n Q;exact(Ye7 _ Env _ _ Q). Qed.
Lemma knows_none(s:state 64 F):knows s[].
Proof. intros x a u H;discriminate H. Qed.
Lemma updates_other(ps:list mlstring) (vs:list(panSem.v 64))x:List.existsb(Yic x)ps=false ->
forall m:fmap mlstring(panSem.v 64),FLOOKUP(m |++ ZIP(ps,vs))x=FLOOKUP m x.
Proof.
revert vs;induction ps as[|p ps IH];intros vs D m;[destruct vs;reflexivity|];destruct vs as[|v vs];[reflexivity|].
cbn[List.existsb]in D;apply orb_false_iff in D as[D0 D];cbn[ZIP];rewrite(proj2(FUPDATE_LIST_THM _)),(IH vs D),FLOOKUP_UPDATE.
destruct(YfA x p);[discriminate D0|destruct(decide _);congruence].
Qed.
Lemma knows_args ps args vs(s:state 64 F):distinct ps=true ->List.Forall2 ranged args vs ->List.length ps=List.length args ->locals s=FEMPTY |++ ZIP(ps,vs) ->knows s(List.combine ps args).
Proof.
intros Di V Le Loc x a u A E;rewrite Loc in E;revert E;generalize(FEMPTY:fmap mlstring(panSem.v 64)).
clear Loc;revert args vs Di V Le A;induction ps as[|p ps IH];intros args vs Di V Le A m E;[discriminate A|].
destruct args as[|b args];[discriminate Le|];inversion V as[|? v ? w V0 Vr];subst;cbn[List.combine rassoc distinct]in A,Di;apply andb_true_iff in Di as[Dp Di].
cbn[ZIP]in E;rewrite(proj2(FUPDATE_LIST_THM _))in E;destruct(YfA x p)as[->|D].
- injection A as <-;apply negb_true_iff in Dp;rewrite(updates_other ps w p Dp),FLOOKUP_UPDATE in E;destruct(decide(p=p));[injection E as <-;exact V0|congruence].
- injection Le as Le;exact(IH args w Di Vr Le A _ E).
Qed.


Lemma sink_sound T n m f:@Ydk F(YaZ m) ->List.Forall row_fine T ->@Ydk F(YaZ(sink T n m f)).
Proof.
intros Env All;unfold sink;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(body_price _ _ _ _ _)as[o|]eqn:B;[|exact Env].
assert(P:@Ydk F(YaZ(m |+ (f,rc o)))).
{ refine(YmI m f ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok m T Env All) (loop_ok m Env)p s[]o M(knows_none s)B r t k E Nt W)). }
destruct(YaZ m f)as[old|];[destruct(_<?_);[exact P|exact Env]|exact P].
Qed.
End Tables.
End Qdhj.

Module QdYr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 Qyy.


Import QbEL Qyy Qas3 QaP Qdn Qb6 QqD.
Import Qdhj QazU.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
 
Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with
| panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end
| Var Local x=>match b with Var Local y=>Yic x y|_=>false end
| Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end
| Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end
| Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end
| panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end
| _=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with
| panLang.Skip=>match b with panLang.Skip=>true|_=>false end
| Assign Local x e=>match b with Assign Local y f=>andb(Yic x y) (exp_same e f)|_=>false end
| Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end
| If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end
| _=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b /\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as <- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(YfA x y);[congruence|discriminate H].
- destruct b as[| | | | | | | | |g m| | | | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z].
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | |g m| | | | |];try discriminate H.
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);destruct f,g;reflexivity.
- destruct b as[| | | | | | | | | | |g r s| | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | | | |g r s| | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
Qed.
Lemma prog_same_eq:forall a b,prog_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;cbn[prog_same]in H;try discriminate H;try(match goal with k:varkind |- _=>destruct k end;try discriminate H);
destruct b;try discriminate H;try reflexivity;try(match goal with k:varkind |- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true |- _=>apply andb_true_iff in H as[? ?]end;
repeat match goal with H:exp_same _ _=true |- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true |- _=>apply IH in H;subst|H:Yic ?x ?y=true |- _=>destruct(YfA x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
 
Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(Yoa*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with
| Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a
| Some o=>match YaZ(fst a) (strlit f)with Some old=>if rc o<?old then(fst a |+ (strlit f,rc o),snd a)else a|None=>(fst a |+ (strlit f,rc o),snd a)end end end
| Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a
| Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Ycm F YI(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Ydk F(YaZ(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Ydk F(YaZ m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as <-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as <-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);
destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydk F(YaZ(fst a |+ (strlit f,rc o)))).
{ refine(YmI(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaZ(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as <- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b & -> & Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((Ya0X,YapB),Yd2N)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(Yhkb F)|constructor]. Qed.
End QdYr.

Module QdYs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1.
Import Qb6 Qdn QaVP Qnj QazU Qtx Qb0r Qbve.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLs length_state.

Import Qbfs.
Import QceT.

Definition economical:=leaves |+ (strlit "memzero",QaQR.zero) |+ (strlit "memcpy",QaQR.copy).
Lemma economical_ok {F}:@Ydk F(YaZ economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaZ in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as <-;exact(QaQR.Yacq F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+ subst f;injection Lookup as <-;exact(QaQR.zero_bound F ps p sh Decl).
+ exact(YaO4 _ _ _ _ _ Decl Lookup).
Qed.
Import QdYq Qdhj QdYr.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition buckets lo hi d:=List.fold_left(take[]) (List.app(List.firstn 4 compact_tree) [Row 12 "merkleize" [top;(lo,hi);(0,8);top]]) (economical,[Ygk7 lo d;log_row]).
Lemma Ykf3 F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1 /\2<=lo) \/ (d=2 /\3<=lo) \/ (d=3 /\5<=lo)) -> good F(buckets lo hi d).
Proof.
intros A B C;unfold buckets;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[exact(Yjxo F lo d A B C)|constructor;[exact(YeGK F)|constructor]]].
Qed.
Definition Ycri:=200000.
Lemma branch F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1 /\2<=lo) \/ (d=2 /\3<=lo) \/ (d=3 /\5<=lo)) ->
(let z:=buckets lo hi d in exists k,k<=Ycri /\ known(fst z)(snd z) (strlit "merkleize") [top;(lo,hi);(0,8);top]=Some(k,(0,0))) ->
row_ok F(strlit "merkleize") [top;(lo,hi);(0,8);top] (Ycri,(0,0)).
Proof.
intros A B C(k & Le & Eq).
destruct(Ykf3 F lo hi d A B C)as(G & T).
intros ps p sh Decl s vs M L Sh R r t j E N W.
destruct(known_ok F _ _ G T _ _ _ Eq ps p sh Decl s vs M L Sh R r t j E N W)as(P & Q).
split;[exact(N.le_trans _ k _ P Le)|exact Q].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Ycri.
Definition Yhh8:row:=(strlit "merkleize",(small_args,(small_price,(0,0)))).
Lemma Yhh7 F:row_fine F Yhh8.
Proof.
change(row_ok F(strlit "merkleize") [top;(0,8);(0,8);top] (Ycri,(0,0))).
intros ps p sh Decl s vs M L Sh R.
assert(C:forall v,ranged(0,8)v->ranged(0,1)v \/ ranged(2,2)v \/ ranged(3,4)v \/ ranged(5,8)v).
{ intros[[w]| |]H;[|left;exact I|left;exact I].
change(inside(0,8)(w2n w))in H;apply YaOM in H;[|lia].
destruct(N.le_gt_cases(w2n w)1)as[H1|H1];[left|right;destruct(N.le_gt_cases(w2n w)2)as[H2|H2];[left|right;destruct(N.le_gt_cases(w2n w)4)as[H4|H4];[left|right]]];cbn[ranged];apply inside_of;cbn[fst snd];lia. }
inversion R as[|? v ? tail H Rest];subst.
inversion Rest as[|? y ? ys H1 T];subst.
destruct(C y H1)as[Y|[Y|[Y|Y]]].
- refine(branch F 0 1 0 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+ exists 168625;vm_compute;split;[discriminate|reflexivity].
+ constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 2 2 1 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+ exists 146532;vm_compute;split;[discriminate|reflexivity].
+ constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 3 4 2 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+ exists 132935;vm_compute;split;[discriminate|reflexivity].
+ constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 5 8 3 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+ exists 119338;vm_compute;split;[discriminate|reflexivity].
+ constructor;[exact H|constructor;[exact Y|exact T]].
Qed.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof. apply Ydab;exact(Yhh7 F). Qed.

Definition tree_state:state2:=(economical,Yhh8::snd QcRA.tree_state).
Lemma compact_good F:good F tree_state.
Proof. split;[apply economical_ok|constructor;[apply Yhh7|exact(proj2(QcRA.compact_good F))]]. Qed.
End QdYs.

Module Qcpa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Import Qbve Qnj QcRz QdYs.
Local Transparent Yi guestAst.
Lemma vector_decl:YmF(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YaiQ);(strlit "memzero",YaiQ)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YawN F).
- exact(Yas7 F).
- exact(YeOM F).
- exact(small_good F).
- exact(YaID F _ 38 96 _(N.le_refl _) (N.le_refl _) (YaW3 F)).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YbOV F(strlit "htr_bytes_vector") [top;(0,96);top]500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YaOM in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YaiQ;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,Ycri,after in *;lia|apply R;[unfold small_price,Ycri,after in *;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qb6 Qdn Qbfs Qtx QceT.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydk F(YaZ fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaZ fast_leaves)YbUs.
End Qcpa.

Module Qdhk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import Qdf6 QcAJ QcRx QcRy.
Import Qcpa.

Definition selected_call f:prog 64:=Call(Some(None,None))f YQY.
Definition selected_price f:=YdL(YaZ fast_leaves)(selected_call f).
Import ListNotations.
Definition single_fee:N:=Eval vm_compute in 60+List.fold_right N.max 0(List.map(fun f=>match selected_price(strlit f)with Some k=>k |None=>0 end) ["htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
Print single_fee.
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YTJ=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YDp w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaQ YI(selected_call f)s)as(j&J).
destruct(YdL5 YQY w f YTJ s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YbqE YQY w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye7 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w YTJ=Some f ->List.In(f,1%nat)YQz ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->Ya s YDp w->Qdx.YbV s request_loop(YaPz rg rb single_fee).
Proof.
intros P In Bound;refine(Yb3Y rg rb single_fee(fun u:state 64 F=>Ya u YDp w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YbqE YQY w f _ a Ka P)in E.
refine(Ya3i YQz f YQY i_key(Var Local YaDT)32 1(fun u=>Ya u YDp w)YaVU In(proj2 Qa2u.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybl YDp(counted_call f YQY i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YbgS _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=YaPz rg rb single_fee.
Definition YlG1 {F}(s:state 64 F):=exists c,c<=4 /\Ya s YDp(n2w c).
Lemma request_loop_work {F}(s:state 64 F):mapped s->YlG1 s->Qdx.YbV s request_loop dispatch_loop_cost.
Proof.
intros M(c & B & K).
assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exact(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ydrx ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Yd40 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ydn3 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ydi4 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ydjz ltac:(vm_compute;discriminate)s M K).
Qed.
End Qdhk.

Module Qdhl.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QU Qrp QAi.
Import Ast.

Local Opaque Yi evaluate source_work.
Definition keyed {F} k w p n:=forall s:state 64 F,mapped s->Ya s k w->YbV s p n.
Lemma YgfD {F} k w c a b x sh f args tail:
@Ydk F c->c f=Some a->x<>k->@keyed F k w tail b->
@keyed F k w(DecCall x sh f args tail) (YI(DecCall x sh f args tail)+(a+b)).
Proof.
intros Env Price Ne Rest s M K.
apply Qbot.bound_call_args;[exact M| |].
- intros vs p ls rt A L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q ret]]|]eqn:D;[|discriminate].
destruct(andb _ _);[|discriminate];injection L as <- _ _.
intros r t j;exact(Env _ _ _ _ _ D Price(set_locals ls(dec_clock s))r t j M).
- intros v u Mu;apply Rest;[exact Mu|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
Lemma Yjnj {F} k w b x sh e tail:
x<>k->@keyed F k w tail b->
@keyed F k w(Dec x sh e tail) ((1+operand_steps e)+b).
Proof.
intros Ne Rest s M K r t j E G W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E G W).
intros v _ u o h;apply Rest;[exact M|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
End Qdhl.

Module QcSp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Lemma Yiu9 {F} f args a(s:state 64 F) :
mapped s ->
(forall body ls rt,entry_call s f args body ls rt ->YbV(set_locals ls(dec_clock s))body a) ->
YbV s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros M call r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as <-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as <-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(call body ls ret Entry)as paid;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;injection W as <-;lia.
Qed.
End QcSp.

Module QdYt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QU Qrp QAi.
Import Ast.

Import Qdn Qdhk Qdhl Qa2u Qcpa QcSp QVA.

Local Opaque Yi evaluate source_work.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaZ fast_leaves)Yahr with Some n=>n|None=>0 end.
Print list_fee.
Lemma list_work {F} c:c<=4->@keyed F YDp(n2w c)Yahr list_fee.
Proof.
intro C.
assert(Weaken:forall b,@keyed F YDp(n2w c)Yahr b->b<=list_fee->@keyed F YDp(n2w c)Yahr list_fee).
{ intros b Q B s M K r t j E G W;exact(N.le_trans _ _ _(Q s M K r t j E G W)B). }
eapply Weaken.
- unfold Yahr;cbn[Yh guestFn_htr_request_list body].
eapply YgfD;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply YgfD;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Yjnj;[discriminate|].
intros s M K;eapply YGN;[exact M| |].
+ exact(request_loop_work s M(ex_intro _ c(conj C K))).
+ eapply Ye7;[exact fast_sound|vm_compute;reflexivity].
- vm_compute;discriminate.
Qed.
End QdYt.

Module QdYu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QU Qrp QAi.
Import Ast.

Import Qa2u QcSp QVA.

Local Opaque Yi evaluate source_work.
Section Sites.
Variable list_fee:N.
Hypothesis list_work:forall {F} c,c<=4->forall s:state 64 F,mapped s->Ya s YDp(n2w c)->YbV s Yahr list_fee.
Import lemmas.
Definition YdCB(p:prog 64):option N:=match p with
| panLang.Call(Some(None,None))f(Const w::_) =>
if bool_decide(f=strlit "htr_request_list")then
if w2n w <=? 4 then Some(YI p+list_fee)else None else None
|_=>None end.
Lemma YjnD {F} p n:YdCB p=Some n->@Ycm F YI p n.
Proof.
destruct p;try discriminate;unfold YdCB.
repeat match goal with |- (match ?x with _=>_ end) = _ -> _ =>destruct x eqn:?;try discriminate end.
intro H;injection H as <-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true |- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _ <=? 4)=true |- _=>apply N.leb_le in L end.
intros s r t k M;refine(Yiu9 _ _ _ _ M _ r t k).
intros body ls rt(vs & Args & Look & _);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>
destruct(Qa3D.YcW6 _ _ _ _ _ _ _ _ 0%nat YDp One w Qban.YdRT Look eq_refl(Qa3D.YcZh s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> & K);
refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.

End Sites.
End QdYu.

Module QdYv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QU Qrp QAi.
Import Ast.

Import Qdn Qdhk Qdhl Qa2u Qcpa QcSp QVA.

Local Opaque Yi evaluate source_work.
Import QdYt.
Import lemmas.
Import QdYu.
Definition total_requests:=Eval vm_compute in match call_site_quote(YdCB list_fee) (YaZ fast_leaves)Qban.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Ycm F YI Qban.requests total_requests.
Proof. refine(Yfzk(YdCB list_fee) (YjnD list_fee(@list_work))_ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QdYv.

Module QdYw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import Qcpa.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YaPz g b)(YdL(YaZ fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YQz ->List.nth_error args j=Some Ycaj ->
leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Ycm F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdL _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Yb3Y g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye7 _ fast_sound _ _ Q a x y i Ma).
- apply(Ya3i YQz f args i_key(Var Local YaDT)32 j);[exact YaVU|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YbgS _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
End QdYw.

Module QdYx.

Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QhZ QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbqx.


Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.

Import QaOT QJ Qaa Qaw Qae QeS QiJ Qh4 Qa4S Qbx8 QcL QceV Qb04.
Import QcRC QcAL Qbfs Qcpa QdYv QmQ Qau Qaj.
 
Import QdYw.
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QbRi.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaZ fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):Ykr root start(YaZ fast_leaves).
Proof. intros f ps p sh n D Q;apply Yfu;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:QbRi.funded start.
Lemma tx_loop_reached:Ycj QG.entry_call start Yazb QbRi.fee.
Proof. exact(QbRi.YlEl start Ms Base Fund). Qed.
Lemma payload_reached:Ycj QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y6m _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=QbRi.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Yfu;change(leaf_loop_fee(YaCi YcdI) (loop_part YcdI)=Some price)in P.
exact(root_loop(YaCi(site YbmA payload))_(Yb28(site YbmA payload))_ price Yfju(proj2(proj2(proj2 YdLt)))P).
Qed.
Definition thin_prices:=fast_leaves |+ (strlit "htr_requests",total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:Ykr QG.entry_call start(YaZ thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaZ,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as <-;destruct YeQw as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as <-;destruct requests_decl as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;apply Yfu,requests_work. }

apply Yfu;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match YdL(YaZ thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:forall input ctxt s0 k,
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
QbRi.funded(set_clock k s0) ->Ycj QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D Fund.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qau.Yad _ _ _ D)as B.
refine(YSo _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B Fund)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.


Print thin_payload_fee. Print thin_merkle.
End QdYx.

Module Qbaq.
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
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "nodedb_build") && bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(YaE transaction_array_mark YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site transaction_array_mark YIr a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.


Example array_writers_exclusion:forallb(YaE transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaE transaction_array_mark Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT transaction_array_mark Yjl array_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End Qbaq.

Module QbMu.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import Qbaq Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qbaq.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaE transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached Yns c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QbMu.

Module QcBd.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import Qbaq Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 QbMu QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Yazi.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:
mapped c ->Ya c(strlit "si")si ->YaG low(globals c) ->
reached Yns c p u ->transaction_array_mark p=true ->
exists h t root,Ya h(strlit "si")si /\Ya h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\Yo h(Yaa root(n2w 32)) /\w2n root+32<=w2n(Yaa root(n2w 32)) /\
w2n(Yaa root(n2w 32))<=w2n Yy /\reached Yns c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached Yazi t p u.
Proof.
intros M Si(root & Ptr & Low & Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold Yns in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaT _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick)end.
injection Args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 32)v C eq_refl Run)as(r & Hp & Room & Ceiling & -> & Mem & G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(Yaa root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in * end.
assert(Here:reached Yns c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(YaT _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QcBd.

Module QcBe.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import Qbaq Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 QbMu QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Example post_decoder_floor_checks:
excludes_site YlV Yl9 Yns=true /\
YjK[]Yns=true /\YhO Yns=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->
YaG low(globals c) ->reached Yns c p u ->transaction_array_mark p=true ->
YaG low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit & Marks & Pure).
refine(Ym0 Yns c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yns c q y C NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->
exists d c base,reached QG.entry_call(set_clock k s0)Ygc d /\evaluate(Ygc,d)=(None,c) /\
reached Yns c p u /\ Yo d base /\ let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ya c(strlit "si")si /\memory c si=panSem.Word(Yaa si(n2w 96)) /\
memory c(Yaa si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n array /\
w2n si+96<=w2n array /\w2n(Yaa si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d & c & At & Run & Suffix).
destruct(YaOO input ctxt s0 k d c D At Run)as(base & Ptr & Local & Obj & Raw & Gap).
destruct(YaOP input ctxt s0 k d c D At Run)as(other & Ptr2 & Floor).
unfold Yo in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as <-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp & H & Bound & _).
unfold Yo in Arr;rewrite Arr in H;injection H as <-.
unfold YbFl in Bound;apply N.max_lub_iff in Bound as(B1 & B2);unfold YcpH in B2.
exists d,c,base;repeat split;assumption || lia.
Qed.
End QcBe.

Module QdYy.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbRi.
Lemma YhD1 {F} (origin start s t:state 64 F)hp n ret:
reached QG.entry_call origin YwW start ->mapped start ->reached YwW start Ycc6 s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->evaluate(Ycc6,s)=(Some(panSem.Return ret),t)->funded origin.
Proof. intros Whole M Site H Lo Hi Nw Cap E.
destruct(YdO8 YwW start s t(strlit "m2")YffU hp ret(path_mapped _ _ _ _ M Site)H Site E)
as(b & z & At & Mb & Lb & Db & Alloc & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(YdO7 YwW start b z(strlit "roots")(Yb9K "ntx")Yff6(n*32+32)hp ret Mb Hb Hi
ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Ye21 b "ntx" n Nb)At Alloc)
as(c & z2 & AtC & Mc & Lc & Mem & Next & Room & Limit & Index & End2).
destruct(YaAC _ _ _ _ YwW start c z2 ret AtC Index)as(v & fin & Zero & Inside & Body & End3);injection Zero as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in *.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence || discriminate).
exists en,n;split;[exact(Qaa.Yn _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yy)with 2952790016 in Limit;lia]].
Qed.
End QdYy.

Module QdYz.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.

Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QbRi QdYy QawY QbvQ.
Lemma Yli5 {F}(origin start s t:state 64 F) (ch:word 64)pl txs n ret:
reached QG.entry_call origin YwW start ->2701131776<=w2n ch ->
mapped start ->YaG(w2n ch)(globals start) ->reached YwW start YaJg s ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
evaluate(YaJg,s)=(Some(panSem.Return ret),t) -> funded origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap E.
assert(Heap:YaG(w2n ch)(globals s)).
{ refine(Ym0 YwW start _(proj1 M)_ YffW tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YwW start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
destruct Heap as(hp & H & Gap & Hi).
destruct(YhkO YwW start s t pl txs n ret At P Tx Count E)as(b & z & Inside & Run & End & Data & Btx & Bn & Kb).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(YhD1 origin start b z hp n ret Whole M Inside Hb ltac:(lia)Hi Bn Cap Run).
Qed.
Theorem Yj64 {F}(origin s t:state 64 F)hp pl out scratch ret:
reached QG.entry_call origin YwW s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaJd(memory s)pl hp scratch ->evaluate(YwW,s)=(Some(panSem.Return ret),t) ->funded origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low & Gap & (extra & ExtraBound & Extra) & (nwd & WCap & WCount) & (bal & BCap & BCount) &
txs & ntx & Tx & TxCount & TCap & TLow & TFit & Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YgB4 s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b & t1 & At & Body & End & Pb & Ch & Ob & ChFit & W1).
pose proof(Yds1 s b hp scratch pl)as Cell1.
exact(Yli5 origin s b t1 hp pl txs ntx ret Whole Lo M Floor At Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)
TCap Body).
Qed.
End QdYz.

Module QdYA.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.

Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbqI.
Import Qbth.
Import QbvQ.
Import Qbyz.
Import QbB1.
Import QbFy QbFz.
Import QawY QbMU.
Import QaJF QbRi QdYz QbaH.
Lemma Yfy8 {F} f args(s t:state 64 F)vs pc ls sh:
evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
extra.OPT_MMAP(eval s)args=Some vs -> lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
child_run(panLang.Call(Some(None,None))f args)s pc(set_locals ls(dec_clock s)).
Proof.
intros E A L;eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|]].
intros Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A,L,Z in E;discriminate.
Qed.
Lemma YiJF {F}(origin s t:state 64 F)hp si pl ch scratch:
reached QG.entry_call origin YbvT s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->
memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->
YaJd(memory s)pl hp scratch ->evaluate(YbvT,s)=(None,t) ->funded origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
pose proof(Yfy8 _ _ _ _ _ _ _ _ E Args L)as Edge.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(YaOJ 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(YdSL s si 0 v pl Si Ptr Read)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(YwW,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yj64 origin en z hp pl ch scratch rv(reached_child _ _ _ _ _ _ Whole Edge)Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YkIO {F}(origin s t:state 64 F)ch si out scratch ret:
reached QG.entry_call origin Y5B s ->2701131776<=w2n ch ->mapped s ->Yo s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaP5(memory s)si ch scratch ->evaluate(Y5B,s)=(Some(panSem.Return ret),t) ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss & Gs & pl & rq & n & Ptr & Cnt & Cap & Rq & Sr & Gr & Table & Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq YbvT YbTz).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YdO8 Y5B s s t(strlit "mark")alloc ch ret M H(reached_root _ _)E)
as(b & z & Site & Mb & Lb & Db & Alloc & End).
assert(Hb:Yo b ch)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(YdO7 Y5B s b z(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch ret Mb Hb Hi ltac:(vm_compute;reflexivity)
ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)
as(c & fin & At & Mc & Lc & Mem & Next & Gap & High & Body & End2).
set(next:=Yaa ch(n2w 128))in *;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
destruct(YaB YbvT _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Here:reached Y5B s YbTz u)by(eapply reached_child;[exact At|apply seq_right_run;exact Hash]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(Yam _ _ Keys Y5B s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin YbvT c).
{ eapply reached_child;[exact(Qaa.Yn _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(YiJF origin c u next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)
ltac:(lia)ltac:(rewrite Mc0;apply(YeQA _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem YjBi {F}(origin s t:state 64 F)si out hp scratch:
reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaP5(memory s)si hp scratch ->evaluate(payload_hash_call,s)=(None,t) ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).
pose proof(Yfy8 _ _ _ _ _ _ _ _ E Args Look)as Edge.
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YgTo _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(YkIO origin en z hp si out scratch val(reached_child _ _ _ _ _ _ Whole Edge)Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End QdYA.

Module QdYB.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import Qbaq Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qbaq.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaE transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached root start Yns c /\reached Yns c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdYB.

Module QdYC.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import Qbaq Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.

Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qbaq.
Definition attempt_mark(p:prog 64):=match p with
|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") && bool_decide(f=strlit "validate_headers")
|_=>false end.
Definition Ygxg f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example attempt_excluded_callers:forallb(YaE attempt_mark Ygxg)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached root start Yns c /\reached Yns c p u.
Lemma crosses_sequence a b:excludes_site attempt_mark Ygxg a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ attempt_excluded_callers Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|];split;[eapply reached_child;[exact At|eapply seq_right_run;eassumption]|eassumption].
Qed.
Theorem YjBa:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration;[reflexivity|]]. Qed.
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
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import Qbaq Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 QbMu QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Yazi.
Lemma YhES {F}(c u:state 64 F)p si low:
mapped c ->Ya c(strlit "si")si ->YaG low(globals c) ->
reached Yns c p u ->attempt_mark p=true ->
exists h t root,Ya h(strlit "si")si /\Ya h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\Yo h(Yaa root(n2w 32)) /\w2n root+32<=w2n(Yaa root(n2w 32)) /\
w2n(Yaa root(n2w 32))<=w2n Yy /\reached Yns c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached Yazi t p u.
Proof.
intros M Si(root & Ptr & Low & Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold Yns in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaT _ _ attempt_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick)end.
injection Args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 32)v C eq_refl Run)as(r & Hp & Room & Ceiling & -> & Mem & G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(Yaa root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in * end.
assert(Here:reached Yns c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(YaT _ _ attempt_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QcBd Qbaq QaJF QawY Qat5 QcBe QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QcC0 QdYA QdYB QbRi Qbaq Qau Qaa.
Theorem Yinl input ctxt s0 k p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->attempt_mark p=true ->funded(set_clock k s0).
Proof.
intros D Path Mark;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YjBa HostMemory _ start _ u p M Site Tail Mark)as(d & c & At & Dec & After & Suffix).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YaWh input ctxt s0 k d c D At Dec)as(base & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(YhES c u p si(w2n fin)Mc Si Floor Suffix Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yaa root(n2w 32))).
{ pose proof(YeBy start d M(Yad _ _ _ D)At)as Ad.
pose proof(Qau.YdqR d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(Yf5V _ _ Mc Ac Rh)as(hp & fp & sp & (Hh & _) & Bound & _).
unfold Yo in Heap;rewrite Heap in Hh;injection Hh as <-;exact Bound. }
exact(YjBi start h t si root(Yaa root(n2w 32))scratch(Yn _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash).
Qed.
End QdYC.

Module Qdhm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QcBd Qbaq QaJF QawY Qat5 QcBe QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc d ->evaluate(Ygc,d)=(None,c) ->
reached Yns c p u ->transaction_array_mark p=true ->Yo d base ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in
memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->
exists t,reached Yazi t p u /\mapped t /\Y7 t /\YbY t Yc3 Yc2 YF /\w2n YF<=w2n si /\w2n si<=w2n pl /\YaG(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word(base+n2w 62)%w /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G',Hfin;rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & Front & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YP _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End Qdhm.

Module QbVT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->
reached q s p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u /\Ya b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yav;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->
forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u /\Ya b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs & Args & Look & _)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
excludes_site transaction_array_mark outside_array_callers handler=true ->
forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->
transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->
forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QbVT.

Module Qdhn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT.
Local Transparent Yi.
Lemma forwards_attempt_l1:forwards_attempt_input(Yh guestFn_attempt_l1).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_here|reflexivity].
Qed.
Lemma forwards_attempt_l2:forwards_attempt_input(Yh guestFn_attempt_l2).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l1|reflexivity].
Qed.
Lemma forwards_attempt_l3:forwards_attempt_input(Yh guestFn_attempt_l3).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l2|reflexivity].
Qed.
Lemma forwards_attempt_l4:forwards_attempt_input(Yh guestFn_attempt_l4).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l3|reflexivity].
Qed.
Lemma forwards_attempt_l5:forwards_attempt_input(Yh guestFn_attempt_l5).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l4|reflexivity].
Qed.
Lemma forwards_attempt_l6:forwards_attempt_input(Yh guestFn_attempt_l6).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l5|reflexivity].
Qed.
Lemma forwards_attempt_l7:forwards_attempt_input(Yh guestFn_attempt_l7).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l6|reflexivity].
Qed.
Lemma forwards_verify_stateless_new_payload:forwards_attempt_input(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply forwards_decl;[discriminate|]).
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l7|reflexivity].
Qed.
Lemma forwards_verify_call:forwards_attempt_input Yazi.
Proof.
eapply forwards_binding with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End Qdhn.

Module Qcfk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT QY QcJ QPi QdB.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:
attempt_body=Dec(strlit "pl")One(YkL(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:
reached attempt_body s p u ->transaction_array_mark p=true ->
Ya s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\Ya v(strlit "pl")pl /\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(Yhm _ _ _ H)as(ptr & ->);
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w 0)Si)H)as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply YaS|apply Yav;[discriminate|exact Si]]].
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ More)as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as <- end;exact More.
Qed.
End Qcfk.

Module Qb7M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT QY QcJ QPi QdB.
Import Qcfk QnN.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers")
[YkL(strlit "si")72;YkL(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists n,Ya s(strlit "n")n /\w2n n<=256.
Proof.
intro E;destruct(YK6 _ _ _ _ _ _ _ E)as(Test & _).
destruct(YMW _ _ _ Test)as(x & n & X & N & Le).
cbn[eval]in X;injection X as <-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:
lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->
pc=headers_body /\ls=(FEMPTY |+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_ && _)%bool;[intros E;injection E as <- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:
code s=Yi ->Ya s(strlit "si")si ->
reached attempt_validation s p u ->transaction_array_mark p=true ->
exists arr n en mid ret,
Yj s si 72=panSem.Word arr /\Yj s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\Ya en(strlit "arr")arr /\Ya en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YkL(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YkL(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yhm _ _ _ A)as(arr & ->);destruct(Yhm _ _ _ B)as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E)as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v))in V;injection V as <- end.
split;[exact(Ym5 _ _ _ _(Ybc _ _ _ _ Si)A)|].
split;[exact(Ym5 _ _ _ _(Ybc _ _ _ _ Si)B)|].
repeat split;assumption || reflexivity.
Qed.
End Qb7M.

Module Qdho.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT QY QcJ QPi QdB.
Import Qb7M Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw.
Import Qcfk Qb7M Qcqy QZ QaS.
Import Qan Qjr Qah QbY.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys :
keeps_key(strlit "keccak_st")YRw headers_body &&
keeps_key(strlit "keccak_pad")YRw headers_body = true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:
mapped s ->Y7 s ->YaG(N.max(w2n si+96)(w2n pl+136))(globals s) ->
Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->
reached Qcfk.attempt_validation s p u ->transaction_array_mark p=true ->
exists v,reached headers_after v p u /\mapped v /\Y7 v /\
Ya v(strlit "si")si /\Ya v(strlit "pl")pl /\memory v si=panSem.Word pl /\memory v pl=panSem.Word raw /\
YaG(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp & fp & sp & P & O) (other & Ptr & Floor & Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaL en hp fp sp)by(unfold YaL;rewrite G;exact P).
pose proof(fun a L R Top=>Yd3P en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin & Grow & Pf & Of & SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_ & _ & _ & _ & PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YP _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yav;[discriminate|exact Si]|];split;[apply Yav;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts & Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yao _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|
split;[exact(eq_trans(Yao _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qdho.

Module QdYD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QcBd Qbaq QaJF QawY Qat5 QcBe QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import Qdhm QbVT Qdhn Qcfk Qb7M Qdho.
Theorem installed_after_headers input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->
exists base v,let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in
reached headers_after v p u /\mapped v /\Y7 v /\Ya v(strlit "si")si /\Ya v(strlit "pl")pl /\
memory v si=panSem.Word pl /\memory v pl=panSem.Word(base+n2w 62)%w /\YaG(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc3) /\
FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc2) /\ w2n YF<=w2n si<=w2n pl /\
exists d c,reached QG.entry_call(set_clock k s0)Ygc d /\evaluate(Ygc,d)=(None,c) /\Yo d base /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d & c & base & At & Dec & Suffix & Hp & _ & Obj & Raw & _).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)
as(t & Rt & Mt & Arena & (St & Pad & As & Ap & Pads & Top) & Front & Order & Floor & Si & O & R & Before).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b & Rb & Sib & Mem & Gl & Cb & Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:Y7 b)by(destruct Arena as(h & fp & sp & P & Or);exists h,fp,sp;split;[unfold YaL;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V & Plb & Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in * end.
assert(Fb:YaG(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w Yc3 Yc2 Mb Ab Fb Siv Plb Ob
ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc3));rewrite Gl;exact St)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc2));rewrite Gl;exact Pad)
As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v & Tail & Mv & Av & Sv & Pv & ObjV & RawV & Fv & Stv & Padv & After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End QdYD.

Module QcSq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT QY QcJ QPi QdB.
Import Qb7M QbyI Qak Quv QnN.


Definition payload_gas_suffix := match headers_after with
|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:
code s=Yi -> excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u -> transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.












Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):
evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.
End QcSq.

Module QdYE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT QY QcJ QPi QdB.
Import Qb7M QbyI Qak Quv QnN.
Import QcSq Qa0U Qae.
Definition gas_limit_args:= [YkL(strlit "pl")88;YkL(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:
code s=Yi ->Ya s(strlit "pl")pl ->Yj s pl 88=panSem.Word limit ->
reached payload_gas_suffix s p u ->transaction_array_mark p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\Ya v(strlit "pl")pl /\5000<=w2n limit /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(YkL(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];
destruct(eval s(YkL(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as <-.
destruct(Yhm _ _ _ A)as(lim & ->);destruct(Yhm _ _ _ B)as(parent & ->).
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w 88)P)A)as L;change(Yj s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as <-.
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(YaHx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
match goal with Body:evaluate(YaHx,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(YevX en mid parent rv C eq_refl Body)as Data;
assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v & Passed & R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(YaHx,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by
(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);
pose proof(Yfn7 en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YbYU _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yav;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(YaHx,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QdYE.

Module QdYF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbMu Qbaq Qax Qaa QkY Qab QrR Qbi Qbz.
Import QbVT QY QcJ QPi QdB.
Import Qb7M QbyI Qak Quv QnN.
Import QcSq.
Definition layout_view {F} (s:state 64 F)l g :=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,
code s=Yi ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v & V & H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X Keep Next F s u p C R Mark;destruct(array_suffix _ _ _ _ _ C X R Mark)as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma layout_global k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->gas_layout_path b ->gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply layout_prefix;[reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_guard a b:excludes_site transaction_array_mark outside_array_callers a=true ->is_raise_guard a=true ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(Yb7B _ G _ _ _ E(or_introl eq_refl))as(_ & ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,Qcfk.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QdYF.

Module Qdhp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QcBd Qbaq QaJF QawY Qat5 QcBe QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import Qdhm QbVT Qdhn Qcfk Qb7M Qdho.
Import QdYD QcSq.
Import QcDc.
Import QdYE QdYF.
Theorem YjgZ input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->
transaction_array_mark p=true ->Yo u array ->
exists base b,let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in
reached db_bindings b p u /\mapped b /\Y7 b /\Ya b(strlit "si")si /\Ya b(strlit "pl")pl /\
YaG(N.max(w2n si+96)(w2n pl+136))(globals b) /\
FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc3) /\
FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc2) /\w2n YF<=w2n si<=w2n pl /\
Yj b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input /\
exists d c,reached QG.entry_call(set_clock k s0)Ygc d /\evaluate(Ygc,d)=(None,c) /\Yo d base /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(installed_after_headers input ctxt s0 k p u array D Path Mark Arr)
as(base & h & Rest & M & Arena & Si & Pl & Obj & Raw & Floor & St & Pad & Order & d & c & Site & Dec & Hp & Saved).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v & R & View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite <-(YlG _ _ _ _ R),(YlG _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(Yjg0 input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yj v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yj in *;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp & _ & Span & Hi);
rewrite Yq by(change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b & Rb & Mb & Gb & Pb & Min & Db & Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite <-(YlG _ _ _ _ Rb),(YlG _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp & fp & sp & (H & Fp & Sp) & A);exists hp,fp,sp;split;[unfold YaL;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp & H & Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yj in *;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qdhp.

Module QcBf.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import Qbaq Qb12 Qbi Qbz.
Definition Ybdy:=Qbaq.transaction_array_mark.
Definition db_off:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example db_unique_check:
forallb(YaE Ybdy db_off)(functions guestAst)=true /\
YeS(fun p=>negb(separated Ybdy db_off p))QG.entry_call=[] /\
YbV1 Ybdy db_off db_bindings=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma YilP {F}(s t:state 64 F):code s=Yi ->reached db_bindings s db_bindings t ->s=t.
Proof.
intros C Path;destruct db_unique_check as(Closed & _ & Safe).
destruct(Ya5 _ _ _ _ Path)as[(_ & E)|(a & x & Child & Tail)];[exact E|].
pose proof(YdHF _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaT _ _ Closed _ _ _ _(Ye5 _ _ _ _ C Child)Off Tail);discriminate.
Qed.
End QcBf.

Module Qdhq.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import Qbaq Qb12 Qbi Qbz.
Import QcBf QFQ.
Definition pre_tx f:=negb(bool_decide(f=strlit "execute_block" \/ f=strlit "process_transaction")).
Definition watch:=QFQ.transaction_array_mark.
Lemma Yilj:
forallb(cut_entry Ybdy watch pre_tx)(functions guestAst)=true /\
Ye0 Ybdy watch pre_tx QG.entry_call=true /\
YeS Ybdy QG.entry_call=[db_bindings].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdhq.

Module Qdhr.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import Qbaq Qb12 Qbi Qbz.
Import QcBf Qdhq QfK.
Definition YaGt:=Yh guestFn_nodedb_build.
Definition YbUV(p:prog 64):=match p with
|Dec k _ _(Seq(While _ _) (DecCall t _ f _ _))=>bool_decide(k=strlit "cap") && bool_decide(f=strlit "htab_new")
|_=>false end.
Definition Yebx f:=db_off f &&negb(bool_decide(f=strlit "nodedb_build")).
Definition YfgL f:=negb(bool_decide(f=strlit "nodedb_build")).
Lemma Yed8:
forallb(cut_entry Ybdy YbUV YfgL)(functions guestAst)=true /\
Ye0 Ybdy YbUV YfgL QG.entry_call=true /\
Ye0 Ybdy YbUV YfgL YaGt=false /\
forallb(YaE YbUV Yebx)(functions guestAst)=true /\
YbV1 YbUV Yebx YaGt=true /\
excludes_site YbUV Yebx Ybpj=true /\YbUV YaGt=true.
Proof. repeat split;try(vm_compute;reflexivity). Qed.
Lemma YhNj {F}(s t:state 64 F):code s=Yi ->reached YaGt s YaGt t ->s=t.
Proof.
intros C Path;destruct Yed8 as(_ & _ & _ & Closed & Safe & _ & Hit).
destruct(Ya5 _ _ _ _ Path)as[(_ & E)|(a & x & Child & Tail)];[exact E|].
pose proof(YdHF _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaT _ _ Closed _ _ _ _(Ye5 _ _ _ _ C Child)Off Tail);congruence.
Qed.
Lemma YilO {F}(start u:state 64 F):
code start=Yi ->reached QG.entry_call start YaGt u ->
exists b,reached QG.entry_call start db_bindings b /\reached db_bindings b YaGt u.
Proof.
intros C At;destruct Yed8 as(Check & Init & Bad & _).
destruct(Yft _ _ _ Check _ _ _ _ C Init Bad At)as(q & b & Mark & Seek & Next).
pose proof(Yc9 Ybdy _ _ _ _ C Seek Mark)as Z;rewrite(proj2(proj2 Yilj))in Z;destruct Z as[<-|[]].
exists b;auto.
Qed.
End Qdhr.

Module QdYG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfX QaJx.
Lemma capacity_test_value {F}(s:state 64 F)n cap:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s Ybdz=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ybdz YUo Yh guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap <? 2*n+2);reflexivity.
Qed.
Theorem Yily {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->
Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->ceiling<dimword 64 ->(exists j:N,w2n cap=2^j) ->evaluate(YUo,s)=(None,t) ->
exists final,Ya t(strlit "cap")final /\2*n+2<=w2n final<=ceiling /\(exists j:N,w2n final=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max Fits;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap -> Len Cap Hi Pow Run;change(evaluate(While Ybdz(YbqO(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(YdsQ(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yav;[discriminate|exact Len]|apply YaS| | |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
destruct Pow as(j & P);exists(j+1);change(w2n(n2w(w2n cap*2):word 64)=2^(j+1));rewrite w2n_n2w,N.mod_small by lia;rewrite N.pow_add_r,<-P;reflexivity.
- injection Run as <-;exists cap;auto 6.
Qed.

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
Import Qdk.
Import Qfu QcD QkX QeQ QpO QhT Qpn Qhg QZ.
Import Qad QaI Qae QY.
Import Qa0 Qff QaSX QbWc Qbc Q3z QaL Qrn Qee QbY QtR.
Import Qbaw Qav QaoU.
Import Parameters.
Import Qf4 QPJ QcTO QaJx QfX QacU.
Lemma YlQe {F}(s t:state 64 F)n:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(YUo,s)=(None,t) ->
exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296 /\(exists j:N,cap=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(Yily s t n(n2w 4)4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(exists 2;reflexivity)E)as(w & Out & Bounds & Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.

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
Import QN QT QU QQ QaSX Qbaw QaXG QaJx Qdf Qbjl QaP QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcp6 Qcf8 QaTB Qat Qad Qae QZ QaoU Qa2 Qik QN QaY Qbd.
Import QcCn QfX QaB Qag.



Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ QbFK.
Import QY QPi QcJ QJ QaoU.
Import Qa6z.
Import alignment.
Import QbIZ Qae Qad QaSX.



Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaSX Qad Qaw.
End QdYG.

Module QdYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QdgM Qa46 Qa3P Qrp QSI Qdx QM9.
Import extra.
Import QdG QhQ Qay Qcf8 QcCn QdYG Qb7F QJ Qag QaSX Qae Qaw Qad.
Lemma Yh8q {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F -> Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
QJ.entry_call s f args body ls ret -> let entry:=set_locals ls(dec_clock s)in Qdx.YbV entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post v u) ->
(forall(u:state 64 F)v,mapped u -> post v u -> Qdx.YbV(set_var key v(set_locals(locals s)u))tail b) ->
Qdx.YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _)eqn:Ar;[|injection W as <-;lia];destruct(clock s=?0)eqn:Tick;[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => assert(Site:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|];split;[unfold lookup_code;rewrite(proj1 M),L,Ar;reflexivity|apply N.eqb_neq;exact Tick]);destruct(call ps body ret ls eq_refl Site)as[paid returns]end;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
clear Ar Args Tick.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaQ YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as <- _;
pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as <-;lia.
Qed.
 
Lemma YhBb {F}(s:state 64 F)tab keys nodes order cap n:
sourceBase<=w2n tab ->2*n+2<=cap ->
Y53 s tab keys nodes order cap 0 ->(exists j:N,cap=2^j) ->n<=1048575.
Proof.
intros Low Enough Index(j & Pow).
destruct Index as[(_ & _ & (( (A & B & C) & D & E & _) & _))|(pos & next & _ & Bound & _)];[|lia].
change(w2n order+(cap+1)*8<=2952790016)in C.
change(2701131776<=w2n tab)in Low.
destruct(N.lt_ge_cases j 22)as[L|H].
- assert(2^j<=2^21)by(apply N.pow_le_mono_r;lia);lia.
- assert(2^22<=2^j)by(apply N.pow_le_mono_r;lia);lia.
Qed.
Theorem YhU6 {F}(s:state 64 F)tab n:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
Ya s(strlit "n")(n2w n) ->n<1073741824 ->
YbV s(Yh guestFn_nodedb_build)returning_price.
Proof.
intros M Hp Range Al Nn Small r t k E Nt W;change(k<=db_count_price 1048575);unfold db_count_price.
apply(Yqr(strlit "cap")One(panLang.Const(n2w 4)) (Seq YUo YaqK)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as <-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(Yze YUo YaqK en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@YdqC F en o u h M).
- intros mid Made;pose proof(YP _ en _ _ Made M)as Mm.
destruct(YlQe en mid n ltac:(unfold en;apply Yav;[discriminate|exact Nn])
ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap & Cp & Bounds & Pow & Fixed).
pose proof(Yf6(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YUo eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yo mid tab)by(unfold Yo;rewrite G;exact Hp).
apply(Yh8q _ _ _ _ db_iter _ _ mid(fun _ _=>n<=1048575));[exact Mm| |].
+ intros ps b sh ls D(vs & Args & Look & _);split.
* intros o u h;exact(YdqB _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
* intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in * end.
destruct(YeK5 c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)
as(_ & (keys & nodes & order & Index) & _).
exact(YhBb u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow).
+ intros u val Mu Bound o z h Run Ok Work.
pose proof(counted_database_iter(set_var(strlit "t")val(set_locals(locals mid)u)) (n2w n)Mu ltac:(apply Yav;[discriminate|exact Fixed])o z h Run Ok Work)as Cost.
rewrite w2n_n2w,N.mod_small in Cost by(change(n<18446744073709551616);lia).
refine(N.le_trans _ _ _ Cost _);unfold db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Bound.
Qed.
End QdYH.

Module QdYI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ Qb7F.
Import QY QPi QcJ QJ QaoU.
Definition witness_database_args off:=[YkL(strlit "si")off;YkL(strlit "si")(off+8)].
Import QdYH Qad Qb7F Qa6A Qae Qaw Q9K.
Import alignment.
Theorem YhVg {F}(s:state 64 F)si off n p ls rt high st pad out:
YtY s high st pad out ->
mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))p returning_price.
Proof.
intros((tab & fp & sp & (Hp & _) & Base & Limit & A0 & B0 & C0 & Al & _) & (hp & Ptr & End & Cap) & St & Pad & Out)M Si Cell Small(vs & Args & Look & Fuel);rewrite Hp in Ptr;injection Ptr as <-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(YkL(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YkL(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as <-.
destruct(Yhm _ _ _ B)as(count & ->).
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;
destruct(_ && _)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch goal with |- Qdx.YbV ?entry _ _=>set(en:=entry)in * end.
assert(Count:Ya en(strlit "n")(n2w n))by reflexivity.
exact(YhU6 en tab n M Hp(conj Base Cap)Al Count Small).
Qed.
End QdYI.

Module QdYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ QbFK.
Import QY QPi QcJ QJ QaoU.
Import Qa6z.
Import alignment.
Import QbIZ Qae Qad QaSX.
Import QbM5.
Import Q9K QbP Qaw Qhp Qlm QaS QdK Qa2 Qdt.
Import Qa6A.
Import QbM6 QFQ Qe8 Qbi Qax.
Import Qdhr Qb7F QcBf Qb12 QfK Qbz Qaf.
Import QdYI.
Lemma witness_step {F}(s u:state 64 F)off key q si n high st pad out:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s YaGt u ->
YbV u YaGt returning_price \/ exists pc ls rt ret t,
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\
reached q(set_var key ret(set_locals(locals s)t))YaGt u.
Proof.
intros M W Si Cell Small At.
destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(a & x & Edge & Tail)];[discriminate Bad|].
pose proof(Ye5 _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>
pose proof(YhVg s si off n pc ls rt high st pad out W M Si Cell Small H)as Cost;
destruct H as(v & A & Look & _);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate]end.
rewrite <-(YhNj _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem YhVb {F}(s u:state 64 F)si n m high st pad out:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(Ybdx(strlit "nodedb"))s YaGt u ->YbV u YaGt returning_price.
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(witness_step s u 40(strlit "nodedb")_ si n high st pad out M W Si N0 N1 Path)as[Done|(pc & ls & rt & ret & t & Site & Run & Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in * end.
destruct(YbFf s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(witness_step b u 56(strlit "codedb")_ si m high st pad out Mb Wb Sib Code M1 Rest)as[Done|(q & ls2 & rt2 & rv & last & Call & End & Tail)];[exact Done|].
destruct Yed8 as(_ & _ & _ & Closed & _ & Off & Hit).
pose proof(YN _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YP _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaT _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
End QdYJ.

Module QdYK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QcC7 QaPJ QcC8 Qa45 QaOY Qcgz.
Import QcUX Qbjq.
Import QcDc.
Import QboR Qdhp Qa6A QfK QNI QbFu Qaj Qau Qa6z QkY Qapx.
Import Qb12.
Import Qbk Qdj Qb0 Qdhq.
Import Qbaq QdYJ Qdhr Qb7F QcBf QJ.
Theorem Yiy4 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
declaredGasLimit input<=200000000 ->
Ycj QG.entry_call(set_clock k s0)YaGt returning_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in *.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YilO start u(proj1 Map)Visit)as(caller & Entry & Rest).
destruct(Qbaq.transaction_array_heap start caller db_bindings Map(Yad _ _ _ D)eq_refl Entry)as(array & Arr & _).
destruct(Qdhp.YjgZ input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)
as(base & b & Self & Mb & Ab & Sb & Pb & Floor & St & Pad & Order & Limit & Min & d & c & Site & Dec & Hp & Save).
pose proof(YilP b caller(proj1 Mb)Self)as <-;change(reached(Ybdx(strlit "nodedb"))b YaGt u)in Rest.
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
set(high:=N.max(w2n si+96)(w2n pl+136))in *.
assert(A:w2n si+96<=high)by apply N.le_max_l.
assert(B:w2n pl+136<=high)by apply N.le_max_r.
assert(Fit:high<dimword 64)by(destruct Floor as(h & _ & U & L);change(w2n Yy)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5o(set_clock k s0)d Ygc M(Yad _ _ _ D)eq_refl Site)as(out & Init & _ & hp & H & Below & _).
unfold Yo in Hp;rewrite Hp in H;injection H as <-.
destruct(Ya5o(set_clock k s0)b db_bindings M(Yad _ _ _ D)eq_refl Entry)as(ptr & Same & Out & _).
rewrite Init in Same;injection Same as <-.
destruct(Yb1F input ctxt s0 k d c D Site Dec)as(h & sc & Ptr & en & last & ret & _ & _ & _ & _ & _ & _ & _ & _ & _ & Span & _).
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;fold si in Span.
assert(Counts:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->
exists n,Yj b si(off+8)=panSem.Word(n2w n) /\n<1073741824).
{ intros name off Choice;destruct(YajX input ctxt s0 k d c base name off Choice D Site Dec Hp)as(n & H & Nn).
fold si in H;exists n;split;[|exact Nn];unfold Yj;rewrite Save;[exact H| |];
destruct Choice as[(_ & ->)|(_ & ->)];rewrite Yq by lia;lia. }
destruct(Counts(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as(n & N0 & N1).
destruct(Counts(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as(m & M0 & M1).
assert(W:YtY b high Yc3 Yc2 out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).

exact(YhVb b u si n m high Yc3 Yc2 out Mb W Sb N0 N1 M0 M1 eq_refl eq_refl
ltac:(change(2701132360<=w2n si);change(w2n YF)with 2701132496 in Order;lia)
ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End QdYK.

Module Qcpb.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QbVX QBz QhZ Qa40 Qtk QBx QMd Qb0 Qxn Qyt.
Import QjV Qgi Qgl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QmQ.
Import Classical_Prop.
Import QcRY QcSo QceW.
Import QdYx.

Definition full(p:prices)block:=QcSo.fast_attempt_rest+QceW.hashes_price+p Init+p Header+block.
Definition cost(p:prices)block:=N.max(entry_total p 0) (1+(p Main+thin_merkle+(full p block+119))).
Definition joint_work(p:prices)block:=N.max(p Oversized) (cost p block).
Theorem joint_cover p n:YHQ p ->YdBM p n ->Ydo2(joint_work p n).
Proof.
intros H BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808(Yyj input))as[Big|Fits].
{ apply(YcF0 input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(YcF0 input out(cost p n));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Use:YbxH input=true ->forall Q,covered_starts Q ->Q input ctxt s0 k).
{ intros Allowed.
unfold YbxH in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YPD input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome). }
destruct(classic(exists u,reached QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt)u))as[(en & Seen)|Off].
2:{ refine(N.le_trans _ _ _ _(N.le_max_l _ _)).
assert(Try:Ycj QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt)0).
{ intros a x z l Reach;exfalso;apply Off;eauto. }
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (Yd6b _ _ _ Try))as Whole.
exact(YdtM(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work). }
refine(N.le_trans _ _ _ _(N.le_max_r _ _)).
assert(Try:Ycj QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (full p n)).
{ destruct(YbxH input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(YeBv input ctxt s0 k u D Path);congruence. }
specialize(Use eq_refl).
intros a x z l Reach M Ev Ok W.
refine(QcSo.fast_reached_attempt _ _ _ _ _ _(QdYK.Yiy4 input ctxt s0 k D Gas)
(Use _ QceW.hashes_covered) (Use _(H Init)) (Use _(H Header))_ a x z l Reach M Ev Ok W).
apply(Use _ BlockReady).
- exact(Yedt(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests))
(Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(thin_merkle_phase input ctxt s0 k D(QdYC.Yinl input ctxt s0 k _ en D Seen eq_refl)) (Yd6b _ _ _ Try))as Whole.
exact(YdtM(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work).
Qed.
End Qcpb.

Module QcBg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import Qa7R QbgK.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with
|panLang.Break=>false
|Seq x y|If _ x y=>straight x && straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call(Some(_,Some(_,(_,h))))_ _=>straight h
|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with
|Assign _ _ _=>true|Seq x y=>plain x && plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with
|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with
|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>
bool_decide(x=y) && bool_decide(w=n2w 0) && bool_decide(v=n2w 24)
|_,_=>false end.
Import QcAX.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with
|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0
|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=
let own:=Z.of_N(bare p)in
match p with
|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),
own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r))
|If _ x y=>let l:=flows b allow x in let r:=flows b allow y in
(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r))
|Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z)
|While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in
(g,if straight q then own else g,own+snd z-b)
|Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in
match k with
|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h))
|Some(_,None)=>(g,d,10000)
|None=>(g,10000,d)end
|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in
(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z)
|Tick=>(own-b,own-b,10000)
|panLang.Return _=>(own,10000,own)
|panLang.Raise _ _=>(own,10000,10000)
|_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with
|panLang.Continue=>false
|Seq x y|If _ x y=>safe b allow x && safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p && ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).


Import SourceDeclarations.
Local Open Scope Z_scope.
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions sourceDeclarations))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QbgK.guest_allow f,QbgK.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 10 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 10 a5.

Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt :
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true /\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt : FLOOKUP env name=Some(args,(p,rt)) ->
valid p=true /\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof. exact(checked_lookup fs 10 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt :
code s=env -> lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true /\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QcBg.

Module Qdhs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Import QcAX QcBg.
Import QOO.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as -> _;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;
try solve[exact(YaSI _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as -> _;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as[[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.

Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with
|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) && doubles x q)then
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 10 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 10 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 10 q else 0
else 0
|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with
|Seq x _=>bonus x st
|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 10 q+second e q st else 0|_=>0 end
|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in *;
repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g: hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;
repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->
credit 10 x e p<=bonus p(set_locals(locals st |+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as <-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 10 p1 + (if doubles x p1 then 3*award 10 p1 else 0) <= award 10 p1 + second(guard x)p1(set_locals(locals st |+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 10 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 10 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->
evaluate(p,st)=(r,u) ->r=None \/ r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as <- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as <- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as <- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as <- _;eapply IHp1|eapply IHp2];eassumption.
Qed.

Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->
second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_ && _)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with |-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with |-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 10 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qdhs.

Module QcSr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Import QcBg.
Import QOO.
Local Opaque evaluate.
Import Qdhs.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->
let balance:=(Z.of_N k+10*Z.of_N(clock(snd out))-10*Z.of_N(clock st)-bonus p st)%Z in
(fst(fst(flows 10 a5 p))<=balance)%Z /\
(fst out=None -> (snd(fst(flows 10 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 10 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p := forall st k,valid p=true -> code st=env defs ->
f p st=Some k -> paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:
is_t p=true -> evaluate(p,st)=(Some r,u) -> r=panSem.TimeOut \/ r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=
repeat multimatch goal with H:paid ?p ?s _ _ |- _ =>
match goal with _: (0<=bonus p s)%Z |- _=>fail 1|_=>pose proof(positive p s)end end;
unfold paid in *;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in *;
let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut -> _ |- _ =>specialize(H ltac:(congruence)ltac:(congruence))end;
repeat match goal with H:_ /\ _|-_=>destruct H end;
try match goal with |-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in * end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);
repeat match goal with H:forall v,?r=Some(panSem.Return v) -> _ |- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;
repeat match goal with H:?r=None -> _ |- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with |-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;
lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof(YCX q 0 eq_refl st)end;
cbn[work_layer]in W;injection W as <-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as <-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st |+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as <-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in *.
+ injection W as <-;cash.
+ destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as <-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as <-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer charge lower q t)eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as <-;cash.
- apply Z.leb_le in V1. unfold Yal in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as <-;cash).
destruct(negb(bool_decide _)); [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 10 p=0%Z \/ (r=None /\ (award 10 p<=snd(fst(flows 10 a5 p))-10)%Z) \/ r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)10);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[YmW]in W;
try solve[injection W as <-;assert(award 10 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];
try solve[injection W as <-;cash].
all: destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all: first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all: destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as <-;cash.
- rename V into V2. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as <-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as <-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in *.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;
try solve[injection W as <-;cash].
all: repeat match goal with
| |- context[if ?test then _ else _] => destruct test
| dest : option(varkind * _) |- _ => destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] => destruct(FLOOKUP m v)
end;try match goal with |- context[set_kvar ?vk _ _ _] => destruct vk end;
try solve[injection W as <-;cash].
all: match goal with |- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as <-;cash.
- rename V into V2. unfold Yi4 in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as <-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as <-;cash].
destruct(clock st =? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in *.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as <-;cash].
destruct(andb _ _); [|injection W as <-;cash].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as <-;cash.
- injection W as <-;destruct(clock st =? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k :
valid p=true -> code s=env defs -> source_work charge p s=Some k ->
paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbV charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QcSr.

Module QdYL.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qbat QN Qay QhQ Qa5 QaH.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcBg Qa7R.
Import SourceDeclarations.
Lemma allowance_ok: List.forallb(ok 10 a5)(functions sourceDeclarations)=true /\ fst(a5(strlit "main"))= (-5)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Definition unmarked_ok:=proj1 allowance_ok.
End QdYL.

Module QcBh.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb7Y Qcft Qtt QaH Qay QG Qaj QN Q0M Qcfw QnM.
Open Scope N_scope.
Import ZArith.
Import Qbr2 QjV QmQ QcK4 QbgK QcK5.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QbPw Qa7R QbVN Qb08 QdgE QcRT.
Import QcBg QcSr QdYL.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 10 a5 entry_call))=(-14)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+14)/10.
Lemma dominates p:bare p<=YI p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:
Ybf8 input out budget -> Yadb input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaQ YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as <-.
rewrite <-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=Yaks)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(QcSr.priced_work_clock _ unmarked_ok YI dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold QcSr.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qdhs.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
End QcBh.

Module QdYM.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import loopLang pan_common.
Import loopSem pan_commonProps.
Open Scope N_scope.
Import loopProps.
 
Section Clock2.
Context {a : N} {ffi_t : Type}.
Implicit Types s t : state a ffi_t.

Lemma Yill l r s q s' ck :
cut_res l(r,s) = (q,s') -> q <> SOME TimeOut -> ck <= clock s' ->
cut_res l(r,set_clock(clock s - ck)s) = (q,set_clock(clock s' - ck)s').
Proof.
unfold cut_res;destruct(IS_SOME r); [intros H _;inversion H;reflexivity|].
rewrite cut_state_set_clock. destruct(cut_state l s)as[s0|]eqn:E;cbn[OPTION_MAP];
[|intros H _;inversion H;reflexivity].
pose proof(cut_state_clock _ _ _ E)as Hc.
destruct(N.eqb_spec(clock s0)0)as[Z|Z];intros H Hq L;inversion H;subst;cbn[clock dec_clock set_clock]in L; [congruence|].
cbn[clock set_clock]. destruct(N.eqb_spec(clock s - ck)0); [lia|].
f_equal. unfold dec_clock,set_clock;cbn[clock]. f_equal. lia.
Qed.
Ltac state_eq :=
unfold dec_clock,call_env,set_var,set_vars,set_globals,set_clock,set_locals,set_memory,set_ffi;
cbn[clock locals globals memory mdomain sh_mdomain code be ffi base_addr top_addr];
f_equal;lia.

Ltac rnt := first[discriminate | assumption | congruence
| match goal with E : cut_res _(?r,_) = (?q,_) |- ?r <> _ =>
eapply cut_res_not_timeout; [exact E|assumption]end].
Theorem Yjzx : forall(p : prog a)t res st ck,
evaluate(p,t) = (res,st) /\ res <> SOME TimeOut -> ck<=clock st ->
evaluate(p,set_clock(clock t - ck)t) = (res,set_clock(clock st - ck)st).
Proof.
enough(G : forall x : prog a * state a ffi_t,forall res st ck,
evaluate x = (res,st) -> res <> SOME TimeOut -> ck<=clock st ->
evaluate(fst x,set_clock(clock(snd x) - ck) (snd x)) =
(res,set_clock(clock st - ck)st))
by(intros p t res st ck[H1 H2];exact(G(p,t)res st ck H1 H2)).
intros x;induction x as[[p t]IH]using(well_founded_induction eval_lt_wf).
intros res st ck H Hres Left;cbn[fst snd]in *.
destruct p;unfold_eval_in H;unfold_eval.
all: repeat first
[rewrite fix_clock_evaluate in H
| split_nonrec H
| match type of H with
| evaluate _ = _ => fail 1
| context[evaluate ?x] =>
let r := fresh "r" in let t := fresh "t" in let E := fresh "Ev" in
destruct(evaluate x)as[r t]eqn:E;cbn beta iota zeta in H
end].
all: try match type of H with(_,_) = (_,_) => injection H as <- <- end.
all: unfold exit_loop in Hres;cbn beta iota in Hres.
all: try(exfalso;apply Hres;reflexivity).
all: repeat match goal with
| E : (?k =? 0)%N = false |- _ =>
let c := fresh "C" in pose proof(proj1(N.eqb_neq _ _)E)as c;revert E
end;intros.
all: repeat match goal with
| E : loop_arith _ _ = SOME _ |- _ =>
let c := fresh "C" in pose proof(loop_arith_clock _ _ _ E)as c;revert E
| E : mem_store _ _ _ = SOME _ |- _ =>
let c := fresh "C" in pose proof(mem_store_clock _ _ _ _ E)as c;revert E
| E : cut_state _ _ = SOME _ |- _ =>
let c := fresh "C" in pose proof(cut_state_clock _ _ _ E)as c;revert E
| E : sh_mem_op _ _ _ _ = (_,_) |- _ =>
let c := fresh "C" in pose proof(sh_mem_op_clock _ _ _ _ _ _ E)as c;revert E
end;intros.
all: repeat match goal with
| E : evaluate _ = (_,_) |- _ =>pose proof(evaluate_clock _ _ _ _ E);revert E
| E : cut_res _(_,_) = (_,_) |- _ =>pose proof(cut_res_clock _ _ _ _ _ E);revert E
end;intros.
all: cbn[dec_clock call_env set_clock set_locals set_var set_vars set_globals set_memory set_ffi clock]in Left.
all: repeat first
[progress(autorewrite with clk)
| progress(cbn beta iota zeta)
| rewrite fix_clock_evaluate
| progress(unfold exit_loop)
| progress(cbn[option_map fst snd])
| match goal with
| E : ?x = _ |- context[?x] =>
tryif is_var x then fail else
lazymatch x with evaluate _ => fail | cut_res _ _ => fail | _ => rewrite E end
end
| match goal with
| |- context[(?k - ?c =? 0)%N] => rewrite(proj2(N.eqb_neq(k - c)0))by(state_cbn;lia)
end
| match goal with
| |- context[evaluate(?c, ?X)] =>
match goal with
| Ev : evaluate(c, ?s') = (?r, ?s'') |- _ =>
replace X with(set_clock(clock s' - ck)s')by state_eq;
let HH := fresh "HH" in
pose proof(IH(c,s')ltac:(prove_lt)r s'' ck Ev ltac:(rnt)ltac:(state_cbn;lia))as HH;
cbn[fst snd]in HH;rewrite HH;clear HH
end
end
| match goal with
| |- context[cut_res ?l(?r, ?X)] =>
match goal with
| E : cut_res l(r, ?Y) = (?q, ?Y') |- _ =>
replace X with(set_clock(clock Y - ck)Y)by state_eq;
rewrite(Yill _ _ _ _ _ ck E ltac:(rnt)ltac:(state_cbn;lia))
end
end].
all: try solve[first[reflexivity | f_equal;state_eq]].
Qed.

End Clock2.
End QdYM.

Module QdYN.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbr2 QbY0.
Import QceZ QcAO Qce2 Qbi6 Qbs7 QcoU.
Lemma simplified_billed: billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap YboT).
Proof.
apply fmap_ext;intro f;unfold billed,YboT;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.

Theorem Yjzr input mem target_mem out events cap pad(base:N) :
(forall addr,ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YCJ input mem)) ->
Yadb input out cap -> sourceBehaviour input=Terminate out events ->
let k:=SUC cap+pad in
exists ck r u,ck<=guest_entry_grade input mem k /\
evaluate(loopLang.Call None(Some first_name) []None,set_clock(SUC cap+ck) (metered_initial input mem base target_mem))=(r,u) /\
Ya54 r out /\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Ycko input mem out events cap source_mem priced src)as(r & u0 & E0 & O & obs).
assert(Nt:r<>Some crepSem.TimeOut)by(intros ->;exact O).
pose proof(crepProps.evaluate_add_clock_eq _ _ _ _ pad(conj E0 Nt))as E.
set(u:=crepSem.set_clock(crepSem.clock u0+pad)u0)in *.
assert(ok : r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YCJ input mem))in *.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YHR s)=(r,YHR u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R : rels(YHR s)t Ybfo LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel Ybfo(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YCJ input mem)))) (fromAList YbVL)).
rewrite Ybsb,simplified_billed;exact YfBI.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck & final & B & run & S & rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] => change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yeq1 in run.
assert(Z:pad<=clock final).
{ rewrite <-(proj1(proj2(proj2 S)));change(pad<=crepSem.clock u0+pad);lia. }
assert(NT:nc_res r<>Some loopSem.TimeOut)by(clear - Nt;destruct r as[[]|];first[discriminate|exfalso;apply Nt;reflexivity]).
pose proof(QdYM.Yjzx _ _ _ _ pad(conj run NT)Z)as Short.
exists ck,(nc_res r),(set_clock(clock final-pad)final);split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m n,
set_clock(clock(set_clock(clock(set_clock j z)+m)(set_clock j z))-n)
(set_clock(clock(set_clock j z)+m)(set_clock j z))=set_clock(j+m-n)z)by reflexivity.
unfold t in Short;rewrite reset in Short.
replace(k+ck-pad)with(SUC cap+ck)in Short by(unfold k;lia);exact Short. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.

Import QbkN QbRf Qce4.
End QdYN.

Module Qdht.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import QaGM.

Import QaIc.
Import QaQT QaMa QfX QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaNI Qbr2 QbY0.
Import QceZ QcAO Qce2 Qbi6 Qbs7 QcoU.
Import QcRP QcRS.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QnM.
Import QbkN QbRf Qce4.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out ->
exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (Ybua input Y1f))=(q,v) /\
q<>Some crepSem.Error /\ q<>Some crepSem.TimeOut.
Import QbkN QbRf Qce4.
Import QdYN.
Definition tight cap large:=SUC cap+5*SUC large.
Lemma charged_inputs cap large :cap<=large -> covered_clock cap -> local_runs large -> YeHB(tight cap large).
Proof.
intros Small P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ygks _ _ _ _ _ E O Nt)as grade.
destruct(Yjzr input Y1f target_mem out events cap(large-cap)base Yb1G T price src)
as(extra & r & u & bound & run & outcome & trace).
cbn zeta in bound.
replace(SUC cap+(large-cap))with(SUC large)in bound by lia.
unfold tight. exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in *;lia|auto].
Qed.
End Qdht.

Module QdYO.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QbvD QAT QnM QmQ QjV Qbuy QbPw QbQJ Qbvg Qb0v Qb0z QbEO Qb0A Qbhg QbVk QbLW QbVl QJv Q0K Qt9 Qa1 QJ Qgi Qgl QhM QkJ.
Open Scope N_scope.

Import QBz QbVm Qb6H Qb6I Qbop QE2 Qb6O Q6Z Q8b.
Import Qb6P QQI QddF QddG Qbmp QbkB Qa4S QbVf.
Import Qced QRR.
Import QcnX QRX.

Import QddK Qdd7.
Import QdTo Qded Qdef QbBP Qb60 QcQp.
Definition Yhe1:=replaced(replaced Ydlq
SystemCall small_system)Requests QbBP.requests_price.
Section StorageScans.
Hypothesis SysScan:Qbyl.Yd0Q.
Hypothesis TxScan:Qbyl.YddB.
Lemma Ylsk:YHQ Yhe1.
Proof.
refine(YBZ _ _ _ _(QbBP.requests_phase(YaUP YaTe YaXD)sharp_blob_price YfcX(precise_builder_ok SysScan))).
exact(YBZ _ _ _ YfyN(small_system_phase(YaUP YaTe YaXD)sharp_blob_price YfcX(precise_builder_ok SysScan))).
Qed.
Import QdfZ QceR.
Definition YghL:=replaced Yhe1 Withdrawals QceR.withdrawal_cost.
Lemma Yjr3:YHQ YghL.
Proof. refine(YBZ _ _ _ _(QdfZ.withdrawal_phase Ydh Yf7)). exact Ylsk. Qed.
Import QcRv QcRw.
Definition union_phases:=replaced(replaced YghL StateRoot QcRv.YcCp)AccessList QcRw.few_list_literal.
Lemma union_phases_ok:YHQ union_phases.
Proof. exact(YBZ _ _ _(YBZ _ _ _ Yjr3 QcRv.state_root_low)QcRw.access_list_few). Qed.
Import QceU.
Import Qdf9.
Definition Yf5T:=replaced union_phases Merkle thin_merkle.
Lemma Yi0J:YHQ Yf5T.
Proof. exact(YBZ _ _ _ union_phases_ok Qdf9.thin_merkle_phase). Qed.
Import QceW QcRP QdWz.
Definition YfBP:=replaced Yf5T Attempt(fast_attempt_rest+QceW.hashes_price).
Lemma YhY6:YHQ YfBP.
Proof. exact(YBZ _ _ _ Yi0J(YiIY _ QceW.hashes_covered)). Qed.
Import Qbvz.


Definition Yf95:=replaced YfBP Init QdgA.capped_state_init.
Lemma init_ok:YHQ Yf95.
Proof. exact(YBZ _ _ _ YhY6 QdgA.init_capped). Qed.
Definition YgbE:=replaced Yf95 Main(QbVm.YaBN+Qdgx.main_tail_fixed).
Lemma Yjfn:YHQ YgbE.
Proof. exact(YBZ _ _ _ init_ok(proj2 Qdgx.startup_phases)). Qed.
Definition YfvY:=replaced YgbE Block Qbvz.log_block_price.
Lemma YhMv:YHQ YfvY.
Proof. exact(YBZ _ _ _ Yjfn Qbvz.log_block_closed). Qed.
Import QdWL QcoX QdWR QbkN.
Import QcRW Qco1.
Definition YaHO:=replaced(replaced YfvY Header Qco1.payload_price)PayloadTrie Qco1.trie_price.
Lemma Yf9F:YHQ YaHO.
Proof. exact(YBZ _ _ _(YBZ _ _ _ YhMv Qco1.wd_header_phase)Qco1.sharp_trie_phase). Qed.
Import Qce2 QbRf.
Import Qb7H QdgP QcRY Qb1c Qdg6 QbMt Qh4 QnC Q5l QNZ Qdg9 QcSk QcSl Qb2 QzL.

Definition Ya9t:N:=98000000000000.

Definition YcmO:=Eval vm_compute in match QcBc.YdmI QbBP.system_flat with Some k=>k|None=>0 end.
Definition YduS:=Eval vm_compute in match Qa4S.YayX YcmO with Some k=>k|None=>0 end.
Print YcmO.
Print YduS.
Lemma check_ok:QcBc.YdmI QbBP.system_flat=Some YcmO.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_ok:Qa4S.YayX YcmO=Some YduS.
Proof. vm_compute;reflexivity. Qed.
Definition request_fee:=200+Qb6Q.receipt_extra+YduS.
Lemma Yg6r:YGj Ya9t Ysy QbBP.system_flat.
Proof.
refine(Yb9 _ _ _(QbBP.system_paid(YaUP YaTe YaXD)sharp_blob_price YfcX(precise_builder_ok SysScan))).
intros input ctxt s0 k Paid s At M H.
exact(YPG QNZ.lean_rate Ya9t s Ysy QbBP.system_flat ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Paid s At M H)).
Qed.
Lemma YlaW:YGj Ya9t request_program request_fee.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ QaKr.covered_table QcBc.Ykzs) (YaI _ _ Yg6r QddF.YicP))).
intros input ctxt s0 k((Env & Recent) & Sys & Scan).
exact(QddG.requests_paid Ya9t _ _ Env YcmO YduS Scan
(QcBc.checked_paid Ya9t _ _ Recent QbBP.system_flat YcmO Sys check_ok)tail_ok).
Qed.



Definition Ye9d:=Eval vm_compute in(4+Qdhi.calm_price both_iteration_flat Qcfj.row_fee).
Definition live_loop:=Eval vm_compute in(4+calm_price both_iteration_flat Qcfj.row_fee).

Definition pooled:=Qb1b.pool(Qb1c.last YaHO) (Qb1c.smaller YaHO)QbBP.system_flat live_loop request_fee 15%nat YaW.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma YhBT:Qb1b.pool(Qb1c.last YaHO) (Qb1c.smaller YaHO)QbBP.system_flat live_loop request_fee 15%nat YaW=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition YlzO:=Qb1b.pool(Qb1c.last YaHO) (Y0L YaHO)QbBP.system_flat Ye9d request_fee 15%nat YaW.
Definition YcDT:=Eval vm_compute in match YlzO with Some n=>n|None=>0 end.
Print YcDT.
Lemma YlzL:Qb1b.pool(Qb1c.last YaHO) (Y0L YaHO)QbBP.system_flat Ye9d request_fee 15%nat YaW=Some YcDT.
Proof. vm_cast_no_check(eq_refl(Some YcDT)). Qed.
Definition spent:=Eval vm_compute in N.max(allowance+Ya9t*234880305)
(YcDT+Ya9t*203641025).
Lemma small_ok:allowance+Ya9t*234880305<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition YbMa:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print YbMa.
Lemma YiTm:region_quote(from_beacon spent)silent Qbvz.block_known Qb0.Yjd=Some YbMa.
Proof. vm_cast_no_check(eq_refl(Some YbMa)). Qed.
Lemma offset_ok:1000<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Lemma YjnX:YcDT+Ya9t*203641025<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Theorem YgDX:YdBM YaHO YbMa.
Proof.
refine(Qb1c.YkaZ YaHO Ya9t QbBP.system_flat live_loop Ye9d request_fee allowance YcDT spent YbMa
QdYg.Yetm ltac:(vm_compute;discriminate)Yg6r(QcSl.priced_live_loop both_rate both_iteration_flat Qcfj.row_fee(QcSk.warm_tx_paid TxScan(YaUP YaTe YaXD)sharp_blob_price)(Qcfj.warm_tx_paid TxScan(YaUP YaTe YaXD)sharp_blob_price)) (Qdhi.priced_live_loop both_rate both_iteration_flat Qcfj.row_fee(QcSk.warm_tx_paid TxScan(YaUP YaTe YaXD)sharp_blob_price)(Qcfj.warm_tx_paid TxScan(YaUP YaTe YaXD)sharp_blob_price))YlaW YlzL YhBT small_ok YjnX offset_ok YiTm).
Qed.


Lemma YlxW n:QcBh.budget_ticks n<=QcoX.budget_ticks n.
Proof. unfold QcBh.budget_ticks,QcoX.budget_ticks;lia. Qed.
Definition union_quote:=QbRf.Yfj6(Qdht.tight(QcBh.budget_ticks(Qcpb.joint_work YaHO YbMa))(QcoX.budget_ticks(Qcpb.joint_work YaHO YbMa))).

Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YT6 baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;apply QbRf.YjHP,Qce2.clock_word_inputs,Qdht.charged_inputs.
- apply YlxW.
- intros input gas out events src ok.
apply QcBh.work_clock;intros c st k r t n D I E O W.
exact(Qcpb.joint_cover _ _ Yf9F YgDX input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(QcoX.YlaK input out events _ src(Qcpb.joint_cover _ _ Yf9F YgDX input gas out events src ok))as Run.
destruct(Yjwj input Y1f out events _ Yb1G Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
Eval vm_compute in Qcpb.joint_work YaHO YbMa.
Print both_iteration_flat.
Print Ya9t.


















End StorageScans.
Check lowered_literal_certificate.
End QdYO.

Module Qb7N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.
Import panProps.
Import Qb0E QdG.
Section Entry.
Context {F:Type}.
Variable C:N.
Lemma here_dec(s:state 64 F)key sh e q n:
(forall v,eval s e=Some v ->Yga C(set_var key v s)q n) ->
Yga C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q v eq_refl o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.

Lemma scan_return(s:state 64 F)p e a:
Yga C s p a ->Yga C s(Seq p(panLang.Return e)) (1+(a+YI(panLang.Return e:prog 64))).
Proof.
intros Ps r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+(a+YI(panLang.Return e:prog 64))+C*room s);lia|exact Y].
- destruct(Ps _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
injection W as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[v|];[destruct(_<=?_)|];injection E as <- <-;split;
try solve[intros;exact(Y eq_refl)].
all:cbn[owed resumes]in *;change(room(empty_locals u))with(room u)in *;change(YI(Seq p(panLang.Return e)))with 1 in *;match goal with |- _+ ?x <= ?y => change(1+(j+(YI(panLang.Return e:prog 64)+0))+x<=y)end;lia.
Qed.
End Entry.

Import QI6 Qaq2.
Import QcoJ.
Definition witness_rate:N:=31000000000000.
Definition body_allowance C:=YI witness_scan + decoder_row + 24*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:
witness_rate<=C -> mapped s ->has_heap s ->YaL s hp fp sp -> YbK hp fp sp ->
Yga C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Ycm F YI(snd YmS)decoder_row)by exact(Ye7 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Fits:YI witness_scan+decoder_row<=8*C /\ 0<C).
{ assert(A:YI witness_scan+decoder_row<=246017860529708)by(vm_compute;discriminate);unfold witness_rate in Big;lia. }
assert(Goal:forall b,Yga C s(Yh guestFn__decode_witness_node_body)b ->b<=body_allowance C+100 ->
Yga C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100)).
{ intros b Q L r t k E Nt W;destruct(Q r t k E Nt W);split;[lia|assumption]. }
eapply Goal.
unfold Yh;cbn[guestFn__decode_witness_node_body body].
eapply here_dec;intros top[= <-];eapply here_dec;intros result[= <-];
eapply here_dec;intros curp Pval;eapply here_dec;intros curn Nval;
eapply here_dec;intros mode[= <-];eapply here_dec;intros slot[= <-];eapply here_dec;intros go[= <-].
eapply scan_return with(a:=body_allowance C).
match goal with |- Yga _ ?st _ _ =>set(entry:=st)end.
assert(Rank:funded entry(Ynk(residual hp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold YEq;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbF(n2w 0) /\ Ya entry Yhp(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros r t k E Nt W.
assert(I:funded_inv C entry(bank C(Ynk(residual hp) []1)))by(split;[exact H|eexists;split;[exact Rank|reflexivity]]).
split.
- pose proof(funded_cost C decoder_row Paid(proj1 Fits) (proj2 Fits)_ _ _ _ _ I E Nt W)as L.
change(room entry)with(room s).
rewrite(YD9 s hp(proj1 P) (proj1(proj2 O))).
change(w2n Yy)with 2952790016.
unfold bank,Ynk,residual,body_allowance in *;cbn[chain_work]in L;nia.
- exact(fun R=>proj2(Yip witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with |- context[YI ?p] => let x:=eval vm_compute in(YI p)in change(YI p)with x end;lia.
Qed.
End Qb7N.

Module QdYP.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import Base Classical.
Import string.
Import QdC Qau QcB.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import QG QT QN QQ Qaa QcL Qaw Qh4 Qb7N Qgi Qgl QhM.
Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Definition funded_body:=Yh guestFn__decode_witness_node_body.
Definition scan_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>
bool_decide(v=strlit "top")&&bool_decide(t=strlit "result")&&bool_decide(n=strlit "cur_p")&&bool_decide(h=strlit "cur_n")|_=>false end.
Theorem body_paid C:witness_rate<=C ->covered_starts(fun _ _ s0 k=>
Ych C QG.entry_call(set_clock k s0)funded_body(body_allowance C+100)).
Proof.
intro Big;refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & Facts).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u Site Mu H;set(start:=set_clock k s0)in *.

assert(A:Y7 u).
{ refine(YkX scan_mark start u funded_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h & fp & sp & Ptr & O).
exact(witness_funded C u h fp sp Big Mu H Ptr O).
Qed.
End QdYP.

Module QdYQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.
Import panProps.
Import Qb0E QdG.
Import QnC Qaq2 Qb7N.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaZ capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import QdYP Qgi Qgl QJ QG.
Definition from_base:N:=854349698409456.
Definition decode_base:N:=854349698409350.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base);
(strlit "_decode_witness_node",848179252378161);(strlit "_decode_witness_node_mpt",848179252378128);
(core_name,848179252378107)].
Lemma core_lookup:FLOOKUP Yi core_name=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(funded_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma funded_reflection:decoder_table=Some funded_prices.
Proof. vm_compute;reflexivity. Qed.
Theorem funded_environment:covered_starts(fun _ _ s0 k=>
Yfq witness_rate QG.entry_call(set_clock k s0) (Ydb funded_prices)).
Proof.
refine(Yb9 _ _ _(body_paid witness_rate(N.le_refl _))).
intros input ctxt s0 k B.
refine(Ycu9 witness_rate _ _ _ chain_names _ _ _ _ funded_reflection).
- intros f ps p sh m L Q;apply Yfu;exact(capped_prices_sound _ f ps p sh m L Q).
- apply YLy.
+ intros f ps p sh m L Q;discriminate Q.
+ intros ps p sh L;rewrite core_lookup in L;injection L as _ <- _;exact B.
Qed.
End QdYQ.

Module QcBi.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QnC.
Import Qb7N QdYQ.

 
Definition ws_prices:=paid_table(over QQJ.YdDV)funded_prices QQJ.Yd6v.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>
Yfq witness_rate QG.entry_call(set_clock k s0) (Ydb ws_layers)).
Proof.
refine(Yb9 _ _ _(YaI _ _ QQJ.YeFs funded_environment)).
intros input ctxt s0 k(E & R).
exact(Ycu9 witness_rate _ _ _ QQJ.Yd6v E _ _ R ws_checked).
Qed.
End QcBi.

Module QcSs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.

Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QcBi Qb7N Qws Q5l QuR.

 
Definition leaf_given:=[(strlit "trie_lookup",Qacy.trie_lookup_price);(strlit "ws_account_leaf",Qbhl.leaf_fee)].
Definition Yjra:=List.map strlit["ws_get_account_optional";"ws_storage_root_of"].
Definition Yb2t:=List.fold_left(YbaL leaf_given)Yjra(YVY leaf_given).
Definition rest_quote:=QnC.paid_quote(YaZ Yb2t)ws_layers Y1R.
Lemma Yjrr {F} root(start:state 64 F):List.Forall(Ycg root start)leaf_given.
Proof.
assert(T:List.Forall(Ycg root start)Qbhl.trie_given).
{ constructor;[refine(YhB _ _ "trie_lookup" _ _ _(Yfu _ _ _ _(Qacy.trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
constructor;[exact(List.Forall_inv T)|constructor;[|constructor]].
intros ps p sh D.
exact(YaEQ root start Qbhl.trie_given(YVY Qbhl.trie_given)(strlit "ws_account_leaf")
(YacT root start Qbhl.trie_given T)_ ps p sh Qbhl.leaf_fee D Qbhl.leaf_checked).
Qed.
Lemma Ygho {F} root(start:state 64 F):Ykr root start(YaZ Yb2t).
Proof.
pose proof(Yjrr root start)as G.
exact(YaEQ root start leaf_given _ _(YaEQ root start leaf_given _ _(YacT root start leaf_given G))).
Qed.
Definition read_flat:=(YNm Yb2t(Yh guestFn_ws_storage_root_of),YaZ YwN(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YI Y1R+(n+100))(m-56*C)in Some(YI YaxI+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(YNm YwN)(YaZ YwN)(full_rate C)no_mark 60 Yi1.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN Yb2t.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Hypothesis Dec:Ycg root start Y25.
Lemma entry_env:Ykr root start(YaZ YwN).
Proof. exact(YfaV root start[Y25](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ych C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ych C root start YaxI n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl & Q3);apply pair_equal_spec in Fl as(Q1 & Q2).
refine(Qdd2.read_paid root start C a m r _(YaJn root start Yb2t(Ygho root start)_ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with |-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ Qyy.YaCr Q2).
intros s R M H;refine(YPG witness_rate C s Y1R r Rc _ M H _);[vm_compute;reflexivity|].
exact(QnC.paid_quote_ok _ _ _ _ _ _ _(Ygho root start)Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:Y2V f p ->Ych C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ych C root start body n.
Proof. intros D P ps body rt L;unfold Y2V in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:Y2V "ws_get_storage"YaxI. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:Y2V "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:Y2V "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ych C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(YNm YwN)(YaZ YwN)rate no_mark 60 p=Some n ->Ych C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(YNm YwN)(YaZ YwN)rate no_mark root start(YaJn root start YwN entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ych C root start Yi1 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
End QcSs.

Module Qdhu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Import Qws.
Import QcSs QcBi Qb7N.
Import Q8C QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Local Opaque evaluate Yi guestAst source_work.

 
Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(Yah5 trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(YNm YwN)(YaZ YwN)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaZ YwN f end.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed Yi1.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:Ycg root start Y25.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->Ych witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(Yeg4 F)as(Nm & All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YbQ7 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->Ych witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->Ych witness_rate root start p m)
by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ych witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as <-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(YFS _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
End Row.
Eval vm_compute in List.map row_quote Qbap.YGf.
End Qdhu.

Module Qdhv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Open Scope N_scope.
Import Qae.
Import QbL.
Import Q65.
Import Q6l.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8C ProtectedGlobal Qbs2 QKs Qbbt.
Import QhU QdK QbP Qhp QeS QbcO Qae.
Import alignment.
 
Lemma YhzN(p:word 64):aligned 3 p ->w2n p mod 8=0.
Proof. intro Al;apply aligned_iff in Al;exact Al. Qed.
Definition Yfnv:=List.app YcUw(List.map strlit["htab_set";"htab_get";"htab_new";"lst_new";"lst_push";"lst_upsert_idx";"bal_ensure_account"]).
Definition Yhxt:=List.fold_left Yp4 Yfnv YK9.
Example add_checked:arena_check Yhxt(Yh guestFn_add_storage_write)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhxe {F}:@Y5i YEs F(Yh guestFn_add_storage_write).
Proof.
refine(Yp8 _ Y6U _ _ _ add_checked).
exact(YoB Yp4(@YtB YEs F)
(@YCI YEs Y6U F)Yfnv
YK9 YaMd).
Qed.
Lemma YgYg {F}(s:state 64 F):has_heap s ->YEs(globals s) ->exists m,room s=1+8*m.
Proof.
intros(low & hp & E & _ & Le)(p & Ep & Al);rewrite E in Ep;injection Ep as <-.
assert(C:YwO(globals s)=w2n Yy-w2n hp).
{ unfold YwO;rewrite E;change((if w2n hp<=?w2n Yy then w2n Yy-w2n hp else 1+w2n Yy)=w2n Yy-w2n hp).
destruct(N.leb_spec(w2n hp)(w2n Yy));[reflexivity|lia]. }
unfold room;rewrite C.
pose proof(YhzN hp Al)as D.
exists((w2n Yy-w2n hp)/8);f_equal.
assert(X:w2n Yy=8*369098752)by(vm_compute;reflexivity);rewrite X in *.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate))as Y;rewrite D in Y.
replace(8*369098752-w2n hp)with(8*(369098752-w2n hp/8))by lia.
rewrite N.mul_comm,N.div_mul;lia.
Qed.
Theorem Yhxd {F}(s t:state 64 F)r:mapped s ->has_heap s ->YEs(globals s) ->evaluate(Yh guestFn_add_storage_write,s)=(r,t) ->settles r=true ->room t=room s \/room t+8<=room s.
Proof.
intros M H Al E S.
destruct(Yip(Yh guestFn_add_storage_write)s t r ltac:(vm_compute;reflexivity)M H E(Yaeo r S))as(Le & Ht).
assert(Ok:successful r)by(destruct r as[[]|];try discriminate S;exact I).
pose proof(Yhxe s t r M Al E Ok)as At.
destruct(YgYg s H Al)as(a & Ea),(YgYg t Ht At)as(b & Eb);rewrite Ea,Eb in *;lia.
Qed.
 
Lemma Yg1g {F}(y:state 64 F):Yayl y ->YEs(globals y).
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & _).
destruct Ts as(RS & _);pose proof RS as((hp & old & fresh & warm & H & Al & _) & _);exact(ex_intro _ hp(conj H Al)).
Qed.
End Qdhv.

Module QcSt.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Import Qb0I QbQ9 Qbbt Qb7w QcAB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QcAC.
Import QcBi Qb7N QcSs Qdhu Qdhv QhU.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Ya46 else if bool_decide(f=strlit "add_storage_write")then Some add_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Ya46) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=59000000000000.
Lemma Yi82:match row_quote(Yh guestFn_idx_start_storage)with Some n=>n<=?lean_extra*32|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Yhxr:match row_quote(Yh guestFn_add_storage_write)with Some n=>n<=?lean_extra*8|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YkGP:match row_quote(Yh guestFn_remove_storage_write)with Some n=>n<=?lean_extra|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Lemma Yf2Q {F} root(start:state 64 F)C1 C2 q n b d:Ych C1 root start q n ->floor_ok q=true ->n<=C2*d ->
(forall s t r,reached root start q s ->mapped s ->has_heap s ->evaluate(q,s)=(r,t) ->settles r=true ->room t=room s \/room t+d<=room s) ->
(forall s,reached root start q s ->calm s q b) ->settled root start C1 C2 q b.
Proof.
intros P Fl Le Gap Q s t r k Re M H E S W.
destruct(Yip _ s t r Fl M H E(Yaeo r S))as(Rt & Ht);split;[|exact Ht].
destruct(Gap s t r Re M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X & _);unfold owed in X;rewrite(Yaeo r S)in X.
assert(C2*(room t+d)<=C2*room s)by(apply N.mul_le_mono_l;lia).
rewrite !N.mul_add_distr_r in *;rewrite N.mul_add_distr_l in *;lia.
Qed.
Section Changing.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ych witness_rate root start p n.
Lemma Yf89 b:(forall s,reached root start(Yh guestFn_idx_start_storage)s ->calm s(Yh guestFn_idx_start_storage)b) ->
settled root start witness_rate lean_extra(Yh guestFn_idx_start_storage)b.
Proof.
intro Calm;pose proof Yi82 as Y;destruct(row_quote _)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(Yf2Q root start _ _ _ n b 32(Quote _ n Qq)_ Y _ Calm);[vm_compute;reflexivity|intros s t r _ M H E S;exact(YezD s t r M H E S)].
Qed.
Lemma Yfnz b:(forall s,reached root start(Yh guestFn_add_storage_write)s ->YEs(globals s)) ->
(forall s,reached root start(Yh guestFn_add_storage_write)s ->calm s(Yh guestFn_add_storage_write)b) ->
settled root start witness_rate lean_extra(Yh guestFn_add_storage_write)b.
Proof.
intros Al Calm;pose proof Yhxr as Y;destruct(row_quote _)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(Yf2Q root start _ _ _ n b 8(Quote _ n Qq)_ Y _ Calm);[vm_compute;reflexivity|intros s t r Re M H E S;exact(Yhxd s t r M H(Al s Re)E S)].
Qed.
Lemma YgSs b:(forall s,reached root start(Yh guestFn_remove_storage_write)s ->calm s(Yh guestFn_remove_storage_write)b) ->
settled root start witness_rate lean_extra(Yh guestFn_remove_storage_write)b.
Proof.
intro Calm;pose proof YkGP as Y;destruct(row_quote _)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(YdlS root start _ _ _ n b(Quote _ n Qq)ltac:(vm_compute;reflexivity)Y Calm).
Qed.
End Changing.
Definition lean_builder_rate:=witness_rate+lean_extra.


Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque row_quote Yb2t YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Theorem Ylsw:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YfcL(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YoE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(Yf89 YbX z Inner _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(Yfnz YbX z Inner _(fun y Ry=>Yg1g y(Entries sys Root z At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(YgSs YbX z Inner _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.

Print lean_price.
End QcSt.

Module QdYR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Import Qb0I QbQ9 Qbbt Qb7w QcAB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QcAC.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Ya46 else if bool_decide(f=strlit "add_storage_write")then Some add_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Ya46) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl YGf)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:
List.In q YGf ->row_quote q=Some n ->Ych witness_rate root start q n ->floor_ok q=true ->
(forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)Ychy q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(YdlS root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(Yip _ s t r Fl M H E(Yaeo r S))as(Rt & Ht);split;[|exact Ht].
destruct(YezD s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X & _);unfold owed in X;rewrite(Yaeo r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YcKz<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in *;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Theorem system_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YfcL(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YGf ->floor_ok q=true ->(forall y,reached YbX z q y ->calm y q b) ->settled YbX z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)Ychy q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbX z q n b In Qq(YoE _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.

Print lean_price.
End QdYR.

Module QdYS.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QcAE QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import Qb7w QdYR.
Import QcBi Qb7N QcSs Qdhu Qdhv QhU QcSt.
Local Opaque row_quote Yb2t YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem Yicr:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YfeS Ydh Yf7)(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- pose proof(fun p n Qp=>YoE _ _ _ _ _ _ _ Rz(Quote p n Qp))as Inner.
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(Yf89 YbX z Inner _ _);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(Yfnz YbX z Inner _(fun y Ry=>Yg1g y(Entries sys z Root At _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(YgSs YbX z Inner _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
End QdYS.

Module Qdhw.
Import NArith Lia.
Import Qgi Qgl QhM QkJ Qbyl.

Open Scope N_scope.

 
Lemma YgZi:QcSt.lean_price<=scan_limit.
Proof. vm_compute;discriminate. Qed.

Theorem Ylus:Yd0Q.
Proof.
refine(Yb9 _ _ _ QcSt.Ylsw).
intros input ctxt s0 k Normal sys z Root At x y r w Rx Mx Hx E Nm W.
destruct(Normal sys z Root At x y r w Rx Mx Hx E Nm W)as[H Hy].
split;[|exact Hy].
eapply N.le_trans;[exact H|apply N.add_le_mono_r;exact YgZi].
Qed.

Theorem YlBj:YddB.
Proof.
refine(Yb9 _ _ _(QdYS.Yicr Ydh Yf7)).
intros input ctxt s0 k Normal sys z Root At x y r w Rx Mx Hx E Nm W.
destruct(Normal sys z Root At x y r w Rx Mx Hx E Nm W)as[H Hy].
split;[|exact Hy].
eapply N.le_trans;[exact H|apply N.add_le_mono_r;exact YgZi].
Qed.
End Qdhw.

Module IRPhasePetrel.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QnM QdYO.

Open Scope N_scope.
Definition YgC4 : N := 673035611825591959968997.
Theorem phase_literal_certificate:Certificate(YT6 baselineSubmission YgC4)(finite YgC4).
Proof. exact(lowered_literal_certificate Qdhw.Ylus Qdhw.YlBj). Qed.
End IRPhasePetrel.
