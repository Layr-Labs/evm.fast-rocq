From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0020 ProofBatch0005 ProofBatch0170 ProofBatch0156 ProofBatch0161 ProofBatch0155 ProofBatch0003 ProofBatch0158 ProofBatch0162 ProofBatch0012 ProofBatch0002 ProofBatch0021 ProofBatch0044 ProofBatch0067 ProofBatch0009 ProofBatch0028 ProofBatch0023 ProofBatch0011 ProofBatch0040 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0037 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0007 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0008 ProofBatch0001 ProofBatch0054 ProofBatch0051 ProofBatch0025 ProofBatch0072 ProofBatch0029 ProofBatch0014 ProofBatch0013 ProofBatch0046 ProofBatch0036 ProofBatch0035 ProofBatch0024 ProofBatch0018 ProofBatch0150 ProofBatch0079 ProofBatch0073 ProofBatch0152 ProofBatch0063 ProofBatch0081 ProofBatch0052 ProofBatch0041 ProofBatch0095 ProofBatch0078 ProofBatch0106 ProofBatch0075 ProofBatch0022 ProofBatch0034 ProofBatch0045 ProofBatch0053 ProofBatch0074 ProofBatch0070 ProofBatch0146 ProofBatch0065 ProofBatch0085 ProofBatch0093 ProofBatch0125 ProofBatch0076 ProofBatch0061 ProofBatch0132 ProofBatch0139 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0126 ProofBatch0134 ProofBatch0062 ProofBatch0129 ProofBatch0080 ProofBatch0120 ProofBatch0089 ProofBatch0151 ProofBatch0105 ProofBatch0112 ProofBatch0119 ProofBatch0153 ProofBatch0042 ProofBatch0043 ProofBatch0015 ProofBatch0017 ProofBatch0019 ProofBatch0157 ProofBatch0160 ProofBatch0087 ProofBatch0148 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_to_lab lab_filter stack_alloc word_to_stack stack_rawcall stack_remove stack_names backend data_to_word bvl_to_bvi labLang lab_to_target word_to_word wordConvs word_depth word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps crepSem crepProps pan_commonProps loopSem loopProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters BaselineCompiler SourceDeclarations MachineConfigCorrect MachineInterference SourceFacts BackendConfigFacts BaselineArtifactLayout.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation HeaderInstallation BitmapSeparation ArtifactFacts NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Galette.cakeml.semantics Require ast fpSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof.
From InitE.Compilation Require StackNames WordPipeline Stack RawCalls CompilerConfig StackAllocation StackRemoval FrontendCrep FrontendLoops FrontendWords Sections Target Complete ConcreteCertificate Frontend Maximum.
From Stdlib Require List Setoid ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_to_labProof stack_rawcallProof stack_allocProof stack_removeProof stack_namesProof lab_filterProof word_gcFunctions backendProof word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof word_depthProof data_to_word_gcProof.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.semantics Require wordConvs wordSem stackSem stackProps labSem targetSem backendProps targetProps labProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts consts_with permute_swap.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Target Require RegisterNameFacts Configuration ReducedTypes.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.semantics.proofs Require evaluateProps semanticsProps.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.

Module Qdpz.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qdpi Qdpw Qdpx Qdph QdXc.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Local Opaque YsC YY6.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=20000.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=read_limit/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in*;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,YlF8,get_price,read_limit in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,YlF8,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,read_limit in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcP in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcP in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcP in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcP in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcP+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcP+3000-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcP+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcP+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcP in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcP in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdpz.

Module Qdq0.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qdpi Qdpw Qdpx Qdpz Qdph QdXc.
Open Scope N_scope.
Definition Ylkr(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcP/\1<=w2n c/\w2n d+w2n c<=YcP+50/\k<=120000000000000+account_rate*w2n c|_=>False end.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(15?=40)=Lt)|exact(eq_refl:(15?=32)=Lt)|exact(eq_refl:(15?=24)=Lt)|exact(eq_refl:(15?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcP ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcP+9 ->
inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->
w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcP+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcP in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcP in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcP in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold Ylkr;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcP,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YkPM p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->QhI.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YkPM];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcP+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=YcP+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with
|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end
|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcP ->w2n(d+n2w 9)%w+1<=w2n p<=YcP+9 ->w2n p+9<=w2n q<=YcP+50 ->
a<=93000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcP+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,Ylkr d v k ->kr v w' k) ->
goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcP+9|- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcP ->w2n(d+n2w 9)%w+1<=w2n p<=YcP+9 ->w2n p+9<=w2n q<=YcP+50 ->
a<=54000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcP+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,Ylkr d v k ->kr v w' k) ->
goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
stage 67000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 80000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 93000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End Qdq0.

Module Qdq1.
Import Qdpy.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 Qdpi Qdpw Qdpx Qdpz Qdq0 Qdph QdXc.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcP ->w2n(d+n2w 9)%w+1<=w2n p<=YcP+9 ->
a<=40000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_base+account_rate*(YcP+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,Ylkr d v k ->kr v w' k) ->
goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_base+account_rate*(YcP+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,Ylkr d v k ->kr v w' k) ->
goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YOQ _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<YcP/\w2n st9+1<=w2n p<=YcP+31)by
(plain;split;[assumption|rewrite cursor_add by(unfold YcP in*;lia);lia]);
assert(Ha:a<=14000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(Ylkq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 25000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=40000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End Qdq1.

Module Qdq2.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdLJ QdOA.
Import finite_map alist.
Import QdO3 QdO5 QdOB QdLp Qae Qa5j Qdpj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
Import QdRH Qdpi Qdq0.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(YcP+10000-w2n(YFY vs+n2w 9)%w) ->kx k) /\forall v w' k,Ylkr(YFY vs)v k ->kr v w' k.
Definition outer_sort_cost:N:=4852995536578124.
Lemma outer_sort_literal:QdO1.far_sort=outer_sort_cost.
Proof. reflexivity. Qed.
Definition account_turn:N:=123000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdRH.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- Yl04 _ _ _ _=>unfold Yl04;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with|- Ykrn _ _ _ _=>unfold Ykrn;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec,YFY;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs)w k) ->
goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yr3 va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgO w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs/\
inside(YgO w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
pose proof(Ykri _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdNz.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6e j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:Ykrm _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply Ykrh in R;pose proof(Ykrg _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Yr3 va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Yr3 va vt vr vi vc vs/\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
pose proof(Ykrp _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdNz.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6e j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite Ykrr in R;pose proof(Ykro _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Definition pair_limit:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+Yyb*(pair_limit+1) ->kx k) ->
(forall i total' w' k,k<=h+10+Yyb*pair_limit ->kn((strlit "total",ValWord total')::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Yr3(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\a0<=h+Yyb*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold pair_limit;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdRH.count_table,list_table,Yr3;reduce.
split;[apply Hx;unfold after,Yyb,pair_limit,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdNz.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6e i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyb,pair_limit,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yyb,get_price,pair_limit,rows_cap in*;split;lia].
+apply Hn;unfold after,Yyb,pair_limit,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*pair_limit+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=pair_limit ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(Y42 p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 3) (Y42 p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfk(fun l0 _ a0=>exists i p:word 64,l0=Y42 p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=pair_limit/\
(p=p0 \/w2n p0<=w2n p<=YcP+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold pair_limit;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdRH.count_table,list_table,Y42,Yr3;reduce.
assert(Gap:w2n p-w2n p0<=YcP+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(YcP+10000-w2n(p+n2w 9)%w)<=YcP+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*pair_limit)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdNz.signed_true i _ ltac:(unfold pair_limit,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=pair_limit)by lia.
assert(Ei:=Y6e i ltac:(unfold pair_limit,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:Ylkr _ ?v _|- _=>unfold Ylkr,YFY in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcP in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcP in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcP in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcP in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yyb*(pair_limit+1)+2*outer_sort_cost+10*YXv.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,outer_sort_cost,Yyb,pair_limit,rows_cap,get_price,YXv,account_turn,account_cap,account_base,account_rate,slot_rate,YcP in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgO w(t+n2w 24)%w)<=pair_limit) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 YJj[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdRH.count_table,list_table;rewrite ?outer_sort_literal.
cbv beta iota zeta delta[YJj guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgO ?v a=YgO w a,B:forall x,YgZ x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(YgO v(t+n2w 24)%w)<=pair_limit)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold Y42,Yr3,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End Qdq2.

Module Qdq3.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Local Abbreviation spec_ok F:=(@QhI.spec_ok F).
 
Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Yds F l ->(forall n,q=Some n ->@Ycm F YI(body_of f0)n) ->@Yds F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.

Definition set_literal:N:=6349299548827.
Lemma set_literal_sound {F}:@Ycm F YI(Yh guestFn_htab_set)set_literal.
Proof. exact(QdYH.YlGA F). Qed.
Definition table_lookup:=with_price YkRF(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Yds F table_lookup.
Proof. apply with_price_sound;[exact YkRG|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=11617701800581.
Lemma ensure_checked:Ymv table_lookup 2(Yh guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yh guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Yds F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(YaIb _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->Ymv ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Ygo n).
Proof.
intros D Q L;eapply Yy1;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(YaIb _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.

Definition Ylks p:=match Ymv ensure_lookup 2(Yh p)with Some k=>k|None=>0 end.
Definition read_cost:=Eval vm_compute in Ylks guestFn_add_storage_read.
Definition touch_cost:=Eval vm_compute in Ylks guestFn_add_touched_account.
Print read_cost. Print touch_cost.
Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Ygo read_cost).
Proof. eapply(counted_spec _ _ _(Yh guestFn_add_storage_read));[found|found|apply N.le_refl]. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Ygo touch_cost).
Proof. eapply(counted_spec _ _ _(Yh guestFn_add_touched_account));[found|found|apply N.le_refl]. Qed.
End Qdq3.

Module Qdq4.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdGf QdGv QIZ Qah QJ QdGh.



Import QxA Qzh QAp QdLH QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdOB Qa5j QtP QpD QbW Qat QaE Qc7.

Local Opaque source_work.
Local Abbreviation YbL:=(Qc9.YbL).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qdq3.
Definition list_table:QhI.specs:=[
(strlit "htab_item",Ykrn);(strlit "add_storage_read",QmH.Ygo read_cost);
(strlit "add_touched_account",QmH.Ygo touch_cost)].
Lemma list_table_ok F:@QhI.specs_ok F list_table.
Proof. unfold list_table;repeat apply QhI.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply QhI.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost:N:=10+scan_rate*(scan_limit+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost ->kx k) ->(forall l w' k,k<=scan_cost ->kn l w' k) ->
(p=list_loop 0/\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1/\src=strlit "ar" /\name=strlit "s2") ->
goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(Yfk(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
3:apply(Yfk(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i& -> &Ih&Co);unfold list_table;reduce;unfold scan_cost,scan_limit in*.
all:split;[apply Hx;unfold after,scan_rate in*;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in*;lia.
all:destruct(QdNz.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=Y6e i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in*;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in*;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->
QhI.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in*.
destruct(YeO x(strlit "i"))as[->|_];[congruence|destruct(YeO x(strlit "cap"))as[->|_];[congruence|destruct(YeO x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->
w2n cap<=scan_limit ->YbL s read_loop scan_cost.
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(QmH.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->
w2n cap<=scan_limit ->YbL s touched_loop scan_cost.
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(QmH.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End Qdq4.

Module Qdq5.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdGf QdGv QIZ Qah QJ QdGh.



Import QxA Qzh QAp QdLH Qdpf QdO0 QxB Qdpg QdO2 QdO3 QdO4 QdO5 QdOB Qa5j QtP QpD QbW Qat QaE Qc7.

Local Opaque source_work.
Local Abbreviation YbL:=(Qc9.YbL).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qdf Qzz QcC Qgb QdLp QdNy QdOC QdRH.
Local Definition sourceBase:N:=2701131776.
Import QdRI QdXh QdXq Qdpi Qdq2.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YJj s(Yh guestFn_bal_encode_account)en ->
YlFV(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\
quick_members(Yh guestFn_bal_encode_account)en/\ YlkV(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcM s hp tab segs recs zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(Yatl _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->
exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.

Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
QdXg.spec_ok YJj s(strlit "bal_encode_account")Qdq2.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdXg.specs_ok YJj s count_table.
Proof. intros A;refine(QdXg.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdXg.YlFU _ _ _(QdRH.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit) ->
YbL s YJj few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(YkPH F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdXq.goes_work YJj s count_table 150 YJj s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgO;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Import Qdq4.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrr X en hp acc rows R out Q ->YCY X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->
YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->
Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->
YbL en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdGw.Yk7w in*;unfold QdGw.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Yks1.
apply Y0M;intros sr E1.
pose proof(QdGw.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdGw.one_shape _ _ _ E1)))as At1.
apply Y0M;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdGw.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6W _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y0M;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YVF X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsB;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7t X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdGw.Yk7v in*;apply Y0M;intros ar E5.
pose proof(QdGw.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdGw.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJQ,YtE;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YVF X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsB;[apply Yks0|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsB;[apply Yks0|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHx _ _ _ _ A6)as(c6&E6& ->);destruct(YHx _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6W _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YVF X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsB;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7u X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ykrz;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End Qdq5.

Module Qdq6.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH QxA Qzh QAp QnU QbS QbW QdLH QkJ Qdpf QdO0 QxB Qdpg QdO2 QdO3 QdO4 QdO5 QdLJ QdOA.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yvq.
Import QdOB Qdpi Qdq1 Qdq2 QdXh QdXq Qdq5 QdOC.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdXg.spec_ok YJj s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdXq.body_ok YJj s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(proj1(Cap u R)) (proj1(proj2(Cap u R))) (proj2(proj2(Cap u R))))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End Qdq6.

Module Qdq7.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Import Qb5z Qpp QZm QaV QZQ Qa4 QaM Qah QLK QYb QaY QbE QmP Qbr QaT QNH Qb1J Qb1I Qch Qa7 QeJ QaN Qdi Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc Qd36 Q64 QCW Q0e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QSu Qoi Qq8 QlG QmL QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qaa Qdu Q7A QT5 QSP QcL QbV QxN Qlr QCA QbC QaM Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 QfP QCM QCG QuY Qfy Qn6 Qcj Ql7 QzS Qir Qs9 QqU QTO Q9A QNH Q64 Qpp QUk QPR QP9 Qd36 Qd3R Qd3P Qd3Q QL4 QnM QhV QI5 Qas9 Qa5f Qa5j QaR QaW Qbb Qbt QaQ Qas QaI QdDp QCT QdLq QdLr QaE4 QB3 Qaxu QdLp QxF QtW QvW QdM2 QdOG QdM3 Q7B.
Open Scope N_scope.
Import QOA Qio Qa5 Qad Qdj QaH Qdz QsT Qfi QdOH QBx Q9D.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QdOI Qcj.
 
Theorem pair_entries {F}(s u:state 64 F)hp h0 r q:Ybe s hp r ->Ybe u h0 q ->table_stride r=24 ->table_stride q=56 ->
Yav(YZ q)r ->
exists c d,Yj s(Yx r)24=panSem.Word c/\memaddrs s(Yx r+n2w 24)%w/\Yj u(Yx q)24=panSem.Word d/\memaddrs u(Yx q+n2w 24)%w/\
w2n c+w2n d<=1966078.
Proof.
intros R Q Wr W Apart.
destruct(YksK s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YksK u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks r++blocks q)).
{ apply YksL;[exact Pr|exact Pq|].
intros x y I J;destruct(YksJ r x I)as(b&n&Sb& ->);destruct(YksJ q y J)as(e&m&Se& ->).
destruct(Apart e m b n Se Sb)as[L|L];[right|left];exact L. }
pose proof(YksI _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)Pairs
(fun x I=>match List.in_app_or _ _ _ I with or_introl A=>Ir x A|or_intror B=>Iq x B end))as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Wr,W in Sum;clear -Sum Hc Hd;lia.
Qed.
End Qdq7.

Module Qdq8.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdGf QdGv QIZ Qah QJ QdGh.



Import QxA Qzh QAp QdLH QdNz QdO0 QxB QdO1 QdO2 QdO3 QdO4 QdO5 QdOB Qa5j QtP QpD QbW Qat QaE Qc7.

Local Opaque source_work.
Local Abbreviation YbL:=(Qc9.YbL).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qdq3.
Definition list_table:QhI.specs:=[
(strlit "htab_item",Ykrn);(strlit "add_storage_read",QmH.Ygo read_cost);
(strlit "add_touched_account",QmH.Ygo touch_cost)].
Lemma list_table_ok F:@QhI.specs_ok F list_table.
Proof. unfold list_table;repeat apply QhI.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply QhI.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost(n:N):N:=10+scan_rate*(n+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost(w2n cap) ->kx k) ->(forall l w' k,k<=scan_cost(w2n cap) ->kn l w' k) ->
(p=list_loop 0/\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1/\src=strlit "ar" /\name=strlit "s2") ->
goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(Yfk(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
3:apply(Yfk(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap/\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i& -> &Ih&Co);unfold list_table;reduce;unfold scan_cost,scan_limit in*.
all:split;[apply Hx;unfold after,scan_rate in*;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in*;lia.
all:destruct(QdNz.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=Y6e i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in*;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in*;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->
QhI.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in*.
destruct(YeO x(strlit "i"))as[->|_];[congruence|destruct(YeO x(strlit "cap"))as[->|_];[congruence|destruct(YeO x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->
w2n cap<=scan_limit ->YbL s read_loop(scan_cost(w2n cap)).
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(QmH.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->
w2n cap<=scan_limit ->YbL s touched_loop(scan_cost(w2n cap)).
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(QmH.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End Qdq8.

Module Qdq9.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL Q6F QcK QfU Qa0 Q5d QY Qak QcX QQ7 QdR Qah Qad Qae QaO Qaq Qf0 QFT Qtv QatS QVJ QVX QW2 Qawc QsC QVQ.
Import alignment.
Import Qas Qcp Qte Q6G QIw QZD Qkk QlP QeP Qfi Qa5 QHQ QgP Qjx.

Import Qf0 QsC QSQ QvF QFT Qtv QyP Qej Qbf Q4i QatN Qasz QbQ Qgb Qio Qfj Qdz Qmn Qnq Qlb Qdj QfK QBa QdM QaH QarI Qaf QbO QG QgV Qi9 QBI Q0Y Qawa.

Import QiH.

Import QN QT QU QY QZ Qae QQ Qad Qac QaG QaK QaZ Qaw QaB Qfu Qhw QJ QaO Qaq Qb2 Quz QWv QF2 QcN QXl QpT QcC QqY QVJ Qawb QVQ QVX Q0I.
Import SourceSemantics.
Import extra.
Import QiH QcK QF2 Qhw QaB QqY QWv Quz.

Import Qfj Qawf Qoh Qib Qdo QaS QpK Qte.



Import Q7Q.

Import Qat QaE QwI Qnv QeX QbS Qmk QgM QgT QaD Qn8 Qa6 Qap QdI QiZ Ql6 Qgs Qlw QiG Qm4 QuW Qw4 Qec QoT QyD QKT QNA Qa1 Qeg Q9E QaB8 QyE QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QfB QaCb Q0E QxG Q2V QIX Q2F Qjc Q3Z QKe Q3P Q5A Q5B Q6N QLe Q1F Ql1 QZc QY7 QaCM QmX Qlj QaC6 QaCQ Q5N QJn QaBs Q5C QaZw QaZx QaCR Qxy Q7o QaCU QaCa QaCZ QabC Qab1 QabD QTc QabF QaCc QabG Q7O Qsp Q9N QabE QabH QTi QO0 Quy Qoe QR4 QRt QSd QvH QSe Qys QLq Qgf QeT QPj QRX QSI QsT QSf QTf QaI QTb QgD QaA Qbb QQc QTq QSV QB7 Qab2 QWa Qab3 QabA QabB QabI QaCd QaCh QaZz QXI QabJ QabK QaBo Q8z Qwd QA6 QN0 QYL Q4g QV3 QCJ QabL QfL Ql2 Qawg QawZ QaC8 QaCF QIH QLY QaCK QaCL QQM QaCf QW0 QawY QabM QawV QVG QVH QTE QV2 QWm QWb QoX QDq QW9 Qbj Q86 QawU Qaxa QcC QaQ.

Import Qag QcD QaP QbJ Qfl QdT Qdd Qbi QcU Qlf Qai QbH QgS QfW Qco Qaa QlC Qml Qmm QlE Qih Qjn Qdp QiO QhN Qmj QlV Qms Qg0 Qku QlO Qmu Qmv Ql0 QdA Qm9 Qn9 Qv6 Qbo QlA Qvy QrM QfV Qaxb QPP.

Import Qpv.

Import Q7C QaEd QaE5 QJC QBv.

Import Base.
Import Qll QjK Qsx QLF QPL QUK QU1 QRL Qdu Qfd QarJ QaV QcS QR6 QUq QT2 QVq QXo QaDh QQk QOF Qnu QfI QfF Qeu Qax QaE1 Qao Qck QFJ QOI QaY QbE Qaxc QBv Qpv Qaxb.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxd Qab Qsk Q1d QeG QAy QbX Qbu ProtectedGlobal.
Import QdY Qaqg Qam QcI Qa2b QaE2 Q3f QaE3 QaER Qqu QaES Qa0L QaET QbD QrJ Qaxa.


Import QsP Qa7 QmW QjW Qhu QZy QZK Qbv Qzo Qe6 QaN QaL Qzr QbF Qfc QlH QoV Qpq Qaxe Qjw Qeu QhV.

Import Qaxf QdL.
Import list.

Import Qaxg.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QauV Qkp Qzz Qhv Qdf QG Qfd Qas QyQ QdV Qb6Q Qb6P Qb6Z Qx5 Qje QQ QfF QeG.

Import QdD8 Qaxh QdD3 QdD4 QdD5 QdD6 QdZ QaD Qvz Qxd Ql0 QdA Qjw Qaxe QarR QdD7 QdGf.

Import QpT Quz QF2 QrJ QnQ QdGg Qpq Qww QBv QCX Qtv Qf0 QFT QiH QW2 QVJ QVQ QVX Qpv QPP Qaq.

Import QdGi QdGj QdGk QdGm QgB QlW Qds Qaw QaP.

Import QdGn QdGo Qac Qoe Qii Qa7j Qgb QcC Qfi Qit Qae Qad.


Import QdGp QPr QVT Qhw QgB.

Import QdGq Ql8.

Import QdGr QdGs.

Import QdGt Qcq QbN Qcs Qax Qft QfO QT.


Import QdGu QdGf QdGv QIZ Qah QJ QdGh.



Import QxA Qzh QAp QdLH Qdpf QdO0 QxB Qdpg QdO2 QdO3 QdO4 QdO5 QdOB Qa5j QtP QpD QbW Qat QaE Qc7.

Local Opaque source_work.
Local Abbreviation YbL:=(Qc9.YbL).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qdf Qzz QcC Qgb QdLp QdNy QdOC QdRH.
Local Definition sourceBase:N:=2701131776.
Import QdRI QdXh QdXq Qdpi Qdq2.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YJj s(Yh guestFn_bal_encode_account)en ->
YlFV(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\
quick_members(Yh guestFn_bal_encode_account)en/\ YlkV(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcM s hp tab segs recs zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(Yatl _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->
exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.

Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
QdXg.spec_ok YJj s(strlit "bal_encode_account")Qdq2.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdXg.specs_ok YJj s count_table.
Proof. intros A;refine(QdXg.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdXg.YlFU _ _ _(QdRH.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTV s tab pair_limit) ->
YbL s YJj few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(YkPH F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdXq.goes_work YJj s count_table 150 YJj s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgO;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Import Qdq8.
Definition few_scanned_cap:N:=scan_cost 1966078+scan_cost 0+few_tail_cap+28.
Lemma Ylkt(s:state 64 F)p a b:YbL s p a ->a<=b ->YbL s p b.
Proof. intros B C r t k E Nt W;exact(N.le_trans _ _ _(B r t k E Nt W)C). Qed.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrr X en hp acc rows R out Q ->YCY X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->
YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->
Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->w2n c8+w2n c24<=1966078 ->
YbL en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24 Joint.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdGw.Yk7w in*;unfold QdGw.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Ylkt.
apply Y0M;intros sr E1.
pose proof(QdGw.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdGw.one_shape _ _ _ E1)))as At1.
apply Y0M;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdGw.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6W _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y0M;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YVF X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsB;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7t X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yap _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdGw.Yk7v in*;apply Y0M;intros ar E5.
pose proof(QdGw.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdGw.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJQ,YtE;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YVF X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsB;[apply Yks0|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsB;[apply Yks0|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHx _ _ _ _ A6)as(c6&E6& ->);destruct(YHx _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6W _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YVF X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsB;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7u X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ykrz;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
clear -Joint.
unfold few_scanned_cap,scan_cost.
revert Joint;generalize(w2n c8) (w2n c24).
intros a b J.
change(10+scan_rate*(1966078+1)+(10+scan_rate*(0+1))+few_tail_cap+28)with(scan_cost 1966078+scan_cost 0+few_tail_cap+28).
apply N.le_trans with(scan_cost b+scan_cost a+few_tail_cap+28).
- unfold scan_cost;generalize(10+scan_rate*(b+1)) (10+scan_rate*(a+1))few_tail_cap;intros.
repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end.
repeat match goal with|-context[operand_steps ?p]=>let n:=eval vm_compute in(operand_steps p)in change(operand_steps p)with n end.
lia.
- unfold scan_cost;pose proof(N.mul_le_mono_l _ _ scan_rate J);unfold scan_rate in*;lia.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End Qdq9.

Module QdqA.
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
Import Qc9 Qa4 Qg1 QU Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QLi QLp QdLp QdNy Qat QaE QJ Qc7 QaQ Qa5j Qfi QlS Qbb QaH Qas QaI QOA QaC Qib Qaw QY QdD4 QdD8 QdHW QdOB QdOC Qcc QdD5 QdGx Qcj QX9 Qad Qau Qbd.


Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbL:=(Qc9.YbL).
Import QdRI.
 
Import Qdpv Qdq6 Qdq7 Qdq9.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->YbL s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(Y0M _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
YbP caller bo arr pl rows n bs cell ->YkAm caller bs low arr ->
YbL(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(Ykre caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&Apart) &Unique&_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaF]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaF]))by(right;right;left;reflexivity).
inversion All as[|a r8 al rest A8 Ar];subst.
inversion Ar as[|a r16 al rest2 A16 Ar2];subst.
inversion Ar2 as[|a r24 al rest3 A24 Ar3];subst.
assert(Diff:Qas.Yx r8<>Qas.Yx r24).
{ inversion Unique as[|x xs N U];intro Eq;apply N;right;left;exact(eq_sym Eq). }
assert(M8:List.In r8(r8::r16::r24::rest3))by(left;reflexivity).
assert(M24:List.In r24(r8::r16::r24::rest3))by(right;right;left;reflexivity).
pose proof(proj1(Fresh _ M8))as I8;pose proof(proj1(Fresh _ M24))as I24.
pose proof(YaQ caller hq r8 I8)as Re8.
pose proof(YaQ caller hq r24 I24)as Re24.
pose proof(Seg _ _ In8 A8 Re8)as X8;pose proof(Seg _ _ In24 A24 Re24)as X24.
destruct A8 as(S8&B8&R8);destruct A24 as(S24&B24&R24).
destruct(pair_entries caller caller hq hq r8 r24 Re8 Re24 R8 R24(Apart _ _ M8 M24 Diff))
as(u&v&Cu&_&Cv&_&J).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qas.Yx r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qas.Yx r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_ _).
- exact(YP4 X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yjmp X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
- rewrite(proj2 K8)in Cu;rewrite(proj2 K24)in Cv;injection Cu as ->;injection Cv as ->;exact J.
Qed.
Definition few_list_literal:N:=Eval vm_compute in few_scanned_cap.
Print few_list_literal.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ Yc3(YaA _ _ Ykp4 YfK)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ybb in Work;exact(N.le_trans _ _ _(Ykp3 _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(Ykrf start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdIi.YkFI input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YJ):word 64).
assert(Lw:w2n low=w2n lg+YJ)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yae _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdqA.

Module QdqB.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW.
Definition Ylku f:=if bool_decide(f=strlit "ceil_log2")then Some(Yme(Yh guestFn_ceil_log2)64)else YaX(Yua YaiB(strlit "max"))f.
Definition Ylkv(g:exp 64)(b:prog 64):option N:=Some(34000000000000).


Definition tree_price:N:=82068190993137.
Lemma Ylkw:normal_quote_using Ylkv Ylku merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylkx {F}:@Yds F Ylku.
Proof.
intros f args p sh n L;unfold Ylku;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros[= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP Yi(strlit "ceil_log2"))=Some(Yh guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as<-.
refine(Yaj2 _ _ _ _ _ L _ _).
+vm_compute in L;injection L as<- _<-;reflexivity.
+intros vs body ls rt E;apply Ya4P;exact(Ya3J _ _ Ya33 vs _ _ _ E).
- exact(YI6 _ _ YaiC _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations Ylkv F merkle.
Proof.
repeat split;intros extra[= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _(Yaj1 Ya3P Ykpo ltac:(vm_compute;reflexivity) (Ya4P _ _ Ykpp)s r t k M E G W)_);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _(Yaj1 extend_loop(Yjo 32*2)ltac:(vm_compute;reflexivity) (Ya4P _ _ Ykpy)s r t k M E G W)_);vm_compute;discriminate.
Qed.

Theorem Ylky {F}:@Ycm F YI merkle tree_price.
Proof. exact(YBe Ylkv Ylku Ylkx merkle tree_price priced_rows Ylkw). Qed.
End QdqB.

Module QdqC.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB.
Definition Ylkz(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some QdqB.tree_price else None.
Lemma Yll0 {F}:@Yds F Ylkz.
Proof.
intros f ps p sh n D;unfold Ylkz;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros[= <-].
rewrite merkle_decl in D;injection D as<- <- <-;exact Ylky.
Qed.
Definition Yll1:=Eval vm_compute in match YdJ Ylkz YRn with Some n=>n|None=>0 end.
Print Yll1.
Lemma Yll2 {F}:@Ycm F YI YRn Yll1.
Proof. refine(Ye6 _ Yll0 _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w(s:state 64 F)j:=exists m,m+j=16/\mapped s/\tree_state m s/\Ya s nkey w/\(m=16 ->w2n w<=offset 16).
Lemma Yll3 {F} w(s:state 64 F):walk_inv w s 16 ->Qc9.YbL s YLi(YI YLi+(YI YLi+Yll1)*16).
Proof.
intros Inv r t k E Good W;refine(Ynt YI outer_guard YRn(walk_inv w)Yll1 _ 16 s r t Inv E Good k W).
intros x j v o u(m&Sum&M&St&N&End)G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia)St N)in G.
destruct(N.ltb_spec(offset m)(w2n w))as[More|Done];[|injection G as<-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(Yll2(dec_clock x)_ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(YfQ YRn ltac:(vm_compute;reflexivity)_ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w(dec_clock x)u M L St N More Step)as(T&H&B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(YQ _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End QdqC.

Module QdqD.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz.
Definition Yll4:=YI YLi+(YI YLi+Yll1)*16.
Definition Yll5:=segment_base Ya49+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work YkqJ(1+(Yll4+Yll5)).
Lemma Yll6 {F}:@Ycm F YI YkqJ tail_fee.
Proof.
intros s r t k M E G W;refine(YVP YkqJ s(1+(Yll4+Yll5))_ r t k E G W).
rewrite(proj2 progressive_shape).
intros a[= <-]b[= <-]c[= <-].
set(u:=set_var szname(ValWord(n2w 1))(set_var off(ValWord(n2w 0))(set_var kname(ValWord(n2w 0))s))).
change(Qc9.YbL u(Seq YLi Ya49) (1+(Yll4+Yll5))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ apply Yzh.
- apply(Yll3 w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(YkqI w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))z Run)as(i&Le&Ki).
pose proof(YQ _ _ _ _ Run Mu)as Mz.
pose proof(YkqL z i Mz Ki Le)as Bound.
pose proof(Yaj0 Ya49 z j ltac:(vm_compute;reflexivity) (proj1 Mz)Work)as Cost.
unfold Yll5;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply Yzh;change YLi with(While outer_guard YRn).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite Ybb in Work;cbn[work_layer]in Work;unfold Qa4.Yao in Work;rewrite Bad in Work;injection Work as<-;unfold Yll4;apply N.le_add_r.
Qed.
End QdqD.

Module QdqE.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q.
Fixpoint prefix_fee(p:prog 64):N:=match p with
|DecCall _ _ f _ q=>YI p+(match YaX YaiB f with Some n=>n|None=>0 end+prefix_fee q)
|_=>tail_fee end.
Lemma Yll7 {F} key sh f args q n:YaX YaiB f=Some n ->
@Ycm F YI q(prefix_fee q) ->
@Ycm F YI(DecCall key sh f args q) (prefix_fee(DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn[prefix_fee];rewrite P.
refine(Yb59 _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt(vs&A&L&Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[p sr]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros x y j;apply(YaiC _ _ _ _ _ D P);exact M.
Qed.
Definition Yll8:=Eval vm_compute in prefix_fee progressive.
Print Yll8.
Lemma Yll9 {F}:@Ycm F YI progressive Yll8.
Proof.
assert(Q:prefix_fee progressive=Yll8)by(vm_compute;reflexivity);rewrite<- Q.
do 3(eapply Yll7;[vm_compute;reflexivity|]).
exact Yll6.
Qed.
End QdqE.

Module QdqF.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt.
Definition roots:=YaiB|+ (strlit "merkleize",QdqB.tree_price) |+ (strlit "merkleize_progressive",Yll8).
Lemma YlQO {F}:@Yds F(YaX roots).
Proof.
exact(YmM _ _ _ _ _ _(YmM _ _ _ _ _ _ YaiC merkle_decl Ylky)progressive_decl Yll9).
Qed.
Definition YllA:=map strlit["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left Yua YllA roots.
Definition Yd5M {F}:@Yds F(YaX leaves):=
Yahr Yua(fun m=>@Yds F(YaX m))YllA
(fun a b H _=>YI6 a b H)YllA roots(fun b H=>H)YlQO.
Eval vm_compute in List.map(YaX leaves)YllA.
End QdqF.

Module QdqG.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz.
Definition YllB:=slot(Var Local Ykqf)i_key 32.
Definition YllC g b n:=YI(While g b)+(YI(While g b)+n)*Yjo 32.
Lemma YllD {F} g b n(K:state 64 F->Prop):
(forall s,K s->K(dec_clock s)) ->no_loop_control b=true ->
(forall s,mapped s->K s->Qc9.YbL s b n) ->moves YllB 32 K b ->
forall s,mapped s->K s->Qc9.YbL s(While g b) (YllC g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold YllC;refine(N.le_trans _ _ _(Ynt YI g b(fun x j=>mapped x/\K x/\ j=1+YkpU YllB 32 x)n _ _ s r t(conj M(conj Inv eq_refl))E Good k W)_).
- intros x j w z y(Mx&J& ->)G V L Step NT;split.
+intros i A;exact(Cost(dec_clock x)Mx(Tick _ J)z y i Step NT A).
+destruct z as[z|].
*destruct z;try lia;exfalso;exact(Ya3x b Plain _ _ Step).
*destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy&a&A&In&A').
change(YkpT YllB x=Some a)in A.
exists(1+YkpU YllB 32 y);split.
-- unfold YkpU;rewrite A,A';apply N.add_lt_mono_l;apply YkpS;[lia|exact In].
-- exact(conj(YQ _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,YkpV;lia.
Qed.
End QdqG.

Module QdqH.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.
Definition rb:=dispatch YSe YU3.
Definition rg:=Ykqj request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YEb w->List.forallb(differs w)YU3=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->
evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YEb)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Ykqp YSe w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybd _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YU3 dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\
(forall i,Ya s i_key i ->dimword 64-Ye5 i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qc9.YbL s request_loop(YI request_loop+(YI request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Ynt YI rg rb no_kind_inv 1000 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0S a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(Ye5 i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaj0 rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YQ7 i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaj0 rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdqH.

Module QdqI.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.
Definition rb:=dispatch YSe YU3.
Definition rg:=Ykqj request_loop.
Definition YllE:N:=Eval vm_compute in match YdJ(YaX leaves)rb with Some n=>n|None=>0 end.
Print YllE.
End QdqI.

Module QdqJ.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YllC g b)(YdJ(YaX leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YRN ->List.nth_error args j=Some YllB ->
leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Ycm F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdJ _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(YllD g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye6 _ Yd5M _ _ Q a x y i Ma).
- apply(YkpY YRN f args i_key(Var Local Ykqf)32 j);[exact YkpR|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YkpZ _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaX leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdqJ.

Module QdqK.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdqJ.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match YdJ(YaX(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition request_fee:=Yme requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End QdqK.

Module QdqL.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG Qc7 QdqI.
Definition YllF(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma YllG {F} args w c g fs(s:state 64 F)j:
Ya s YEb w ->bool_decide(w=n2w c)=false ->
source_work YI(dispatch args fs)s=Some j ->
exists k,source_work YI(dispatch args((c,g)::fs))s=Some k/\ k<=10+j.
Proof.
intros K D W;cbn[dispatch];rewrite Ybb;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite<-Ybb,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma YllH {F} args w fs(s:state 64 F):
Ya s YEb w ->List.forallb(differs w)fs=true ->
exists k,source_work YI(dispatch args fs)s=Some k/\ k<=YllF fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite Ybb;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(YllG args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold YllF in*;cbn[List.length];lia].
Qed.

Lemma YllI {F} args w f fs(s:state 64 F)j:
Ya s YEb w ->pick w fs=Some f ->
source_work YI(Call(Some(None,None))f args)s=Some j ->
exists k,source_work YI(dispatch args fs)s=Some k/\ k<=YllF fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(YllG args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold YllF in*;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite Ybb;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite Ybb in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=YllF((c,f)::fs)+10+j);lia].
- assert(Kt:Ya t YEb w)by(unfold Ya;rewrite(Ybk YEb(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K).
destruct(YllH args w fs t Kt R)as(k&T&L);rewrite<-Ybb,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=YllF((c,f)::fs)+10+j);unfold YllF in*;cbn[List.length];lia].
Qed.

Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSe.
Definition selected_price f:=YdJ(YaX leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YU3=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YEb w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdJ _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaN YI(selected_call f)s)as(j&J).
destruct(YllI YSe w f YU3 s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(Ykqq YSe w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye6 _ Yd5M _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End QdqL.

Module QdqM.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Local Transparent Yi guestAst.
Lemma YllJ:YlI(strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (Yh guestFn_pack_bytes) (Comb[One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition packed(vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=
YkPf vs<=96/\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct[ValWord p;ValWord c])w k.
Definition pack_table:specs:=[(strlit "alloc",Ygo 100);(strlit "memcpy",YlHq);(strlit "memzero",YlHq)].
Lemma YllK F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(Y0w F).
- exact(YlHr F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPj F)).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
- apply specs_nil.
Qed.
Lemma YllL(n:word 64) (c:word 64):w2n n<=96 ->
wordLang.word_sh ast.Lsr(n+n2w 31)%w(w2n(n2w 5:word 64))=Some c ->
w2n c<=3/\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr(n+n2w 31)%w 5)=Some c)in E;injection E as<-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma YllM F:@spec_ok F(strlit "pack_bytes")packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(YllK F)YllJ eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,YlHq;cbn[Yh body].
lwalk;try solve[apply X;unfold after in*;lia].
- change(w2n n<=4096);lia.
- exact(proj2(YllL n w0 Few Sh)).
- apply R;[unfold after in*;lia|exact(proj1(YllL n w0 Few Sh))].
Qed.
End QdqM.

Module QdqN.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import QdZb QdZh.

Import QdZl QdWX QkL QdMG QdNl.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma YllN F:row_fine F log_row.
Proof.
refine(Ykci F(strlit "ceil_log2") [(0,8)]200(0,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(0,8)(w2n n))in B;apply Ykco in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yvp in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QdqN.

Module QdqO.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF QdMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKN YaX length_state.

Import QdqF QdqN.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply Yd5M|constructor;[apply YllN|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply Ykch.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QdqO.

Module QdqP.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Import QdMG QkL QdqM QdqO.
Local Transparent Yi guestAst.
Lemma vector_decl:YlI(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygo 100);(strlit "heap_release",Ygo 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlHq);(strlit "memzero",YlHq)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YkS0 F).
- exact(YkS1 F).
- exact(YllM F).
- exact(small_good F).
- exact(YlHr F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPj F)).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(Ykci F(strlit "htr_bytes_vector") [top;(0,96);top]2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply Ykco in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlHq;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QbS QcV QdqF Qpw QdqN.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Yds F(YaX fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(leaves,vector_row::snd tree_state)_)).
split;[apply Yd5M|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaX fast_leaves)YllA.
End QdqP.

Module QdqQ.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdqH QdqI QdqK QdqL QdqP.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSe.
Definition selected_price f:=YdJ(YaX fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YU3=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YEb w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdJ _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaN YI(selected_call f)s)as(j&J).
destruct(YllI YSe w f YU3 s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(Ykqq YSe w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye6 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w YU3=Some f ->List.In(f,1%nat)YRN ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->Ya s YEb w->Qc9.YbL s request_loop(YllC rg rb single_fee).
Proof.
intros P In Bound;refine(YllD rg rb single_fee(fun u:state 64 F=>Ya u YEb w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(Ykqq YSe w f _ a Ka P)in E.
refine(YkpY YRN f YSe i_key(Var Local Ykqf)32 1(fun u=>Ya u YEb w)YkpR In(proj2 QdNn.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybk YEb(counted_call f YSe i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YkpZ _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=YllC rg rb single_fee.
Lemma request_loop_work {F}:@Ycm F YI request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YEb w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YU3 in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl YkqY _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl YkqZ _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykqa _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykqb _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykqc _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaX leaves)Ykqr with Some n=>n|None=>0 end.
Lemma list_work {F}:@Ycm F YI Ykqr list_fee.
Proof.
refine(YBe(fun _ _=>Some dispatch_loop_cost)_ Yd5M _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match YdJ(YaX request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Ycm F YI requests total_requests.
Proof. refine(Ye6 _(YmM _ _ _ _ _ _ Yd5M Ykqx list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QdqQ.

Module QdqR.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdqP.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YllC g b)(YdJ(YaX fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YRN ->List.nth_error args j=Some YllB ->
leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Ycm F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdJ _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(YllD g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye6 _ fast_sound _ _ Q a x y i Ma).
- apply(YkpY YRN f args i_key(Var Local Ykqf)32 j);[exact YkpR|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YkpZ _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaX fast_leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdqR.

Module QdqS.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.
Definition rb:=dispatch YSe YU3.
Definition rg:=Ykqj request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YEb w->List.forallb(differs w)YU3=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->
evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue/\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YEb)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Ykqp YSe w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybd _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YU3 dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s/\unlisted s/\j<=dimword 64/\
(forall i,Ya s i_key i ->dimword 64-Ye5 i<=j).
Eval vm_compute in segment_base rb.
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qc9.YbL s request_loop(YI request_loop+(YI request_loop+118)*dimword 64).
Proof.
intros M U r t k E Good W;refine(Ynt YI rg rb no_kind_inv 118 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma&A&Cap&Rank)G Nz Tick Step NT.
destruct(Ya0S a i_key(Var Local(strlit "n"))v G Nz)as(i&I&Low).
change(Ye5 i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x&u&No&NC&Same)].
+rewrite Yes in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaj0 rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as<-.
rewrite(YQ7 i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+rewrite No in Step;injection Step as<- <-;split.
*intros h P;pose proof(Yaj0 rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
*destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdqS.

Module QdqT.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF QdMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKN length_state.

Import QdqF QdqN.

Definition economical:=leaves|+ (strlit "memzero",QdYD.zero) |+ (strlit "memcpy",QdYD.copy).
Lemma economical_ok {F}:@Yds F(YaX economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaX in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdYD.YkRu F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdYD.zero_bound F ps p sh Decl).
+exact(Yd5M _ _ _ _ _ Decl Lookup).
Qed.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(economical,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[apply YllN|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Eval vm_compute in match snd tree_state with(_,(_, (x,_)))::_=>x|_=>0 end.
Print small_price.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply Ykch.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QdqT.

Module QdqU.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Import QdMG QkL QdqM QdqT.
Local Transparent Yi guestAst.
Lemma vector_decl:YlI(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygo 100);(strlit "heap_release",Ygo 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlHq);(strlit "memzero",YlHq)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YkS0 F).
- exact(YkS1 F).
- exact(YllM F).
- exact(small_good F).
- exact(YlHr F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPj F)).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(315910500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(Ykci F(strlit "htr_bytes_vector") [top;(0,96);top]315910500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply Ykco in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlHq;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QbS QcV QdqF Qpw QdqN.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Yds F(YaX fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaX fast_leaves)YllA.
End QdqU.

Module QdqV.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdqS QdqI QdqK QdqL QdqU.
Definition single_fee:N:=2700000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSe.
Definition selected_price f:=YdJ(YaX fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YU3=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YEb w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdJ _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaN YI(selected_call f)s)as(j&J).
destruct(YllI YSe w f YU3 s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(Ykqq YSe w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye6 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w YU3=Some f ->List.In(f,1%nat)YRN ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->Ya s YEb w->Qc9.YbL s request_loop(YllC rg rb single_fee).
Proof.
intros P In Bound;refine(YllD rg rb single_fee(fun u:state 64 F=>Ya u YEb w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(Ykqq YSe w f _ a Ka P)in E.
refine(YkpY YRN f YSe i_key(Var Local Ykqf)32 1(fun u=>Ya u YEb w)YkpR In(proj2 QdNn.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybk YEb(counted_call f YSe i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YkpZ _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=YllC rg rb single_fee.
Lemma request_loop_work {F}:@Ycm F YI request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YEb w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YU3 in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl YkqY _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl YkqZ _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykqa _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykqb _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykqc _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaX leaves)Ykqr with Some n=>n|None=>0 end.
Lemma list_work {F}:@Ycm F YI Ykqr list_fee.
Proof.
refine(YBe(fun _ _=>Some dispatch_loop_cost)_ Yd5M _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match YdJ(YaX request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Ycm F YI requests total_requests.
Proof. refine(Ye6 _(YmM _ _ _ _ _ _ Yd5M Ykqx list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QdqV.

Module QdqW.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import Qgq Qei QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG QdqR QdqQ.
Definition outer_prices r:=leaves|+ (strlit "htr_payload",QdqR.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match YdJ(YaX(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition YllO:=Eval vm_compute in merkle_cost total_requests.





Print YllO.
End QdqW.

Module QdqX.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.

Import QdqQ Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR.

Import QkL.
 
Definition heaped(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs/\Yl36 w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held(G:list(panSem.v 64) ->Prop) (n:N) (P:list(panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs/\Yl36 w/\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->Yl36 w' ->space w'<=space w ->kr v w' k.
Lemma YllP F f ps body sh G n P:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(heaped G n P) ->@spec_ok F f(held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh(Gv&Hw&Hx&Hr)r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs(fun k=>k<=n) (fun v _ k=>k<=n/\P vs v)M W L Sh(conj Gv(conj Hw(conj(fun _ h=>h) (fun v _ k a b=>conj a b))))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le&Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as<- <- <-.
destruct(YhK body s t _ Fl M(proj2(Yl38 s w W)Hw)E eq_refl)as(Rm&Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(Yl38 t _ W')Ht)|rewrite<-(Yl37 t _ W'),<-(Yl37 s w W);exact Rm].
Qed.
 
Definition YllQ:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word n)]=>
(forall k,k<=100 ->kx k) /\Yl36 w/\forall v w' k,k<=100 ->Yl36 w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma YllR F:@spec_ok F(strlit "alloc")YllQ.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn[YllQ]in H;try contradiction;destruct H as(Hx&Hw&Hr).
pose proof(Y0w F ps body sh D s w _(fun k=>k<=100)(fun _ _ k=>k<=100)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as C.
pose proof(Yl3D F ps body sh D s w[ValWord n] (fun _=>True)(fun _ w' _=>Yl36 w' /\space w'+w2n n<=space w)M W L Sh
(conj(fun _=>Logic.I)(conj Hw(fun _ _ _ a b=>conj a b)))r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1&_&C),T as(w' &W' &T1&T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma YllS w:space w<=2952790018.
Proof.
assert(Lim:w2n Yz=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
 
Lemma YllT:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YllU:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YllV:N:=28.
Definition modest(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word n)]=>w2n n<=2^YllV|_=>False end.
Definition log_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=YllV/\w2n n<=2^w2n d|_,_=>False end.
Lemma YllW(d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl(n2w 1)d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by exact Ld;change(w2n(n2w 1:word 64))with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem YllX F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)YllT eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,YllV in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(Yfk(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold after;lia].
- intros l w1 a(d& -> &Ld&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(YllW(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply Yvp in G1;cbn[word_cmp]in G1;rewrite YqR in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YkRW by(unfold wrap;lia);unfold after;lia].
+apply YAu in G1;cbn[word_cmp]in G1;rewrite YqR in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,YllV;split;assumption].
Qed.
Definition one_of(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs with[a;b]=>v=a \/v=b|_=>False end.
Theorem YllY F:@spec_ok F(strlit "max") (heaped(fun _=>True)100 one_of).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)YllU eq_refl);intros vs w kx kr Sh(_&Hw&Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma YllZ F:@spec_ok F(strlit "heap_mark") (heaped(fun _=>True)100(fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&_&Hx&Hr);exact(YkS0 F ps body sh D s w vs kx kr M W L Sh(conj Hx(fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP Yi(strlit "heap_mark")=Some(ps,(Yh guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem Ylla F:@spec_ok F(strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(YllP F _ _ _ _ _ _ _ YllT ltac:(vm_compute;reflexivity) (YllX F)). Qed.
Theorem Yllb F:@spec_ok F(strlit "max") (held(fun _=>True)100 one_of).
Proof. exact(YllP F _ _ _ _ _ _ _ YllU ltac:(vm_compute;reflexivity) (YllY F)). Qed.
Theorem Yllc F:@spec_ok F(strlit "heap_mark") (held(fun _=>True)100(fun _ _=>True)).
Proof. destruct mark_lookup as(ps&sh&D);exact(YllP F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (YllZ F)). Qed.
End QdqX.

Module QdqY.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.

Import QdqQ Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR QkL QdqX.

 
Definition Ylld:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->YaX QdqP.fast_leaves f=Some n ->@spec_ok F f(Ygo n).
Proof. intros D Q;exact(Yy1 F _ _ _ _ _ D(QdqP.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition Ylle:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));
(strlit "alloc",YllQ);(strlit "memcpy",guarded QK8.fits copy_price YkPg);(strlit "memzero",guarded QK8.fits YkPk(fun _ _=>True));(strlit "sha256_pair",Ygo Ylld);(strlit "heap_release",Ygo 5)].
Lemma Yllf F:@spec_ok F(strlit "sha256_pair") (Ygo Ylld).
Proof. flat. Qed.
Lemma Yllg F:@spec_ok F(strlit "heap_release") (Ygo 5).
Proof. flat. Qed.
Lemma Yllh F:@specs_ok F Ylle.
Proof.
unfold Ylle;repeat(apply specs_cons;[|]);[exact(Ylla F)|exact(Yllb F)|exact(Yllc F)|exact(YllR F)|exact(YkPj F)|exact(YkPl F)|exact(Yllf F)|exact(Yllg F)|exact specs_nil].
Qed.
Lemma Ylli:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yllj(vs:list(panSem.v 64)):Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28/\w2n l<=2^28|_=>False end.
Definition Yllk:N:=1360000000000.
 
Lemma Ylll(a:word 64):w2n a<=2^28 ->w2n(a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma Yllm(c:word 64)r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb(negb(bool_decide(1=0)))false)with false in H;injection H as<-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small(a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in*;rewrite<-(n2w_w2n a),<-(n2w_w2n b)at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma Ylln b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with|- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t|- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition Yllo:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma short_price a b:copy_price[a;b;panSem.Val(Word(n2w 32))]=Yllo.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with|- QK8.fits[_;_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end;
rewrite ?short_price in*;unfold Yllo in*.
 
Lemma Yllp(n d s:word 64)a b:log_of[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->
space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln)Sh Sp;unfold YllV in Ld;pose proof(YllW(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite Ylll in Sp by exact Up;pose proof(YllS b);pose proof(YllS a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply Ylll;change(2^28)with 268435456;lia.
- rewrite Ylll;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>
destruct(Yllp n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Vn& ?Vr)end.
Lemma copy_most a b(x:word 64):w2n x<=2952790016 ->copy_price[a;b;panSem.Val(Word x)]<=35433480902.
Proof. intro H;exact(Ylln 38 96(w2n x)2952790016 H). Qed.
Lemma Yllq a(x:word 64):w2n x<=2952790016 ->YkPk[a;panSem.Val(Word x)]<=23991419371.
Proof. intro H;exact(Ylln 36 65(w2n x)2952790016 H). Qed.
Ltac bulk:=repeat match goal with
|H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(copy_most a b x ltac:(lia)));clear H
|H:?k<=YkPk[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(Yllq a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,YllQ,guarded,priced,Ygo.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem Yllr F:@spec_ok F(strlit "merkleize") (heaped Yllj Yllk(fun _ _=>True)).
Proof.
apply(body_ok F Ylle 40 _ _ _ _ _(Yllh F)Ylli eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn&Gl).
unfold guestFn_merkleize;open_step;unfold Ylle;twalk;try solve[apply Hx;unfold after,Yllk in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,Yllk in*;lia].
all:try solve[apply Hr;[unfold after,Yllk in*;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold QK8.fits,YkPf;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,Yllk in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,Yllk;lia|split;intro Gc].
- apply Yvp in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,Yllk in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(Yllm _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Yfk(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,Yllk;lia|split;intro Gj].
+apply Yvp in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylld in*;try solve[apply Hx;unfold after,Yllk in*;lia].
eexists;split;[reflexivity|rewrite YkRW by(unfold wrap;lia);unfold after;lia].
+apply YAu in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,Yllk in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,Yllk in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Yfk(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=1351272000100+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,Yllk;lia|split;intro Gj].
+apply Yvp in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylld in*;try solve[apply Hx;unfold after,Yllk in*;lia].
eexists;split;[reflexivity|rewrite YkRW by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,Yllk in*;lia].
all:apply Hr;[unfold after,Yllk in*;lia|exact Logic.I].
Qed.
Theorem Ylls F:@spec_ok F(strlit "merkleize") (held Yllj Yllk(fun _ _=>True)).
Proof. exact(YllP F _ _ _ _ _ _ _ Ylli ltac:(vm_compute;reflexivity) (Yllr F)). Qed.
End QdqY.

Module QdqZ.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.

Import QdqQ Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR QkL QdqX QdqY.

 
Definition few:N:=92274688.
Definition Yllt(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n<=few|_=>False end.
Definition Yllu:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",YllQ);(strlit "merkleize",held Yllj Yllk(fun _ _=>True));
(strlit "memcpy",guarded QK8.fits copy_price YkPg);(strlit "memzero",guarded QK8.fits YkPk(fun _ _=>True));(strlit "sha256_pair",Ygo Ylld);(strlit "heap_release",Ygo 5)].
Lemma Yllv F:@specs_ok F Yllu.
Proof.
unfold Yllu;repeat(apply specs_cons;[|]);[exact(Yllc F)|exact(YllR F)|exact(Ylls F)|exact(YkPj F)|exact(YkPl F)|exact(Yllf F)|exact(Yllg F)|exact specs_nil].
Qed.
Lemma Yllw:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Yllx:N:=20410000000000.
Lemma Ylly(c:word 64)r:w2n c<=2^28 ->wordLang.word_sh ast.Lsl c 2=Some r ->w2n r=4*w2n c.
Proof.
intros L H;change(2^28)with 268435456 in L;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
rewrite lsl_value by lia;change(2^2)with 4;rewrite N.mod_small by(unfold wrap;lia);lia.
Qed.
Lemma Yllz a:YkPk[a;panSem.Val(Word(n2w 32))]=296.
Proof. vm_compute;reflexivity. Qed.
Ltac brief:=short;rewrite ?Yllz in*;try match goal with|- QK8.fits[_;panSem.Val(Word(n2w 32))]=>vm_compute;reflexivity end.
 
Definition Ylm0(base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),
l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\Yl36 w/\a<=h+(Yllk+300)*k.
Theorem Ylm1 F:@spec_ok F(strlit "merkleize_progressive") (heaped Yllt Yllx(fun _ _=>True)).
Proof.
apply(body_ok F Yllu 40 _ _ _ _ _(Yllv F)Yllw eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold Yllt,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold Yllu;twalk;try assumption;try solve[apply Hx;unfold after,Yllx in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Yfk(Ylm0 base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after,Yllk;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ak);reduce;split;[apply Hx;unfold after,Yllk,Yllx in*;lia|split;intro Gc].
- apply Yvp in Gc;cbn[word_cmp]in Gc;rewrite YqR in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
twalk;try assumption;unfold Yllj,Yllk in*;try solve[apply Hx;unfold after,Yllx in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(Ylly _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YkRW by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after,Yllk;lia|shown;fail].
- clear Gc;assert(Ak':a<=20400000006000)by(unfold Yllk in Ak;lia);clear Ak;twalk;brief;try solve[apply Hx;unfold after,Yllx in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(Yfk(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=20400000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,Yllx;lia|split;intro Gj].
+apply Yvp in Gj;cbn[word_cmp]in Gj;
assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold Ylld in*;try solve[apply Hx;unfold after,Yllx in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,Yllx in*;lia].
all:apply Hr;[unfold after,Yllx in*;lia|exact Logic.I].
Qed.
 
Lemma Ylm2 F:@spec_ok F(strlit "mix_in_length") (Ygo 2590459791455).
Proof. flat. Qed.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped Yllt Yllx(fun _ _=>True));(strlit "mix_in_length",Ygo 2590459791455)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(Ylm1 F)|exact(Ylm2 F)|exact specs_nil]. Qed.
Lemma Ylm3:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=23000459792000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem Ylm4 F:@spec_ok F(strlit "htr_plist_chunks") (heaped Yllt list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)Ylm3 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold Yllt in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold Yllx in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
 
Definition Ylm5(_:list(panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few|_=>False end.
Lemma copy_flat F:@spec_ok F(strlit "memcpy") (Ygo 3825909825638).
Proof. flat. Qed.
Lemma Ylm6 F:@spec_ok F(strlit "memzero") (Ygo 2590459777786).
Proof. flat. Qed.
Definition pack_table:specs:=[(strlit "alloc",YllQ);(strlit "memcpy",Ygo 3825909825638);(strlit "memzero",Ygo 2590459777786)].
Lemma Ylm7 F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(YllR F)|exact(copy_flat F)|exact(Ylm6 F)|exact specs_nil]. Qed.
Lemma Ylm8:FLOOKUP Yi(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_pack_bytes,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition Ylm9:N:=6416369604000.
Lemma chunk_count(c:word 64)r a b:wordLang.word_sh ast.Lsr c 5=Some r ->space a+w2n(r*n2w 32)%w<=space b ->w2n r<=few.
Proof.
intros H Sp;unfold wordLang.word_sh in H;destruct(andb(negb _)_);[discriminate H|];injection H as<-.
pose proof(YllS b);pose proof(YllS a);unfold few.
set(r:=word_lsr c 5)in*;assert(V:w2n r=w2n c/32)by(unfold r;rewrite w2n_lsr;reflexivity).
pose proof(Ymu c)as Bc;change wrap with 18446744073709551616 in Bc.
pose proof(N.div_mod(w2n c)32 ltac:(discriminate))as Dm.
assert(E:w2n(r*n2w 32)%w=32*w2n r).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
lia.
Qed.
Theorem YlmA F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)Ylm9 Ylm5).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(Ylm7 F)Ylm8 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try solve[apply Hx;unfold after,Ylm9 in*;lia].
all:apply Hr;[unfold after,Ylm9 in*;lia|unfold Ylm5,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem YlmB F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)Ylm9 Ylm5).
Proof. exact(YllP F _ _ _ _ _ _ _ Ylm8 ltac:(vm_compute;reflexivity) (YlmA F)). Qed.
 
Definition YlmC:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)Ylm9 Ylm5);
(strlit "htr_plist_chunks",heaped Yllt list_fee(fun _ _=>True));(strlit "heap_release",Ygo 5)].
Lemma YlmD F:@specs_ok F YlmC.
Proof. unfold YlmC;repeat(apply specs_cons;[|]);[exact(Yllc F)|exact(YlmB F)|exact(Ylm4 F)|exact(Yllg F)|exact specs_nil]. Qed.
Lemma YlmE:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YlmF:N:=29416829397000.
Theorem YlmG F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)YlmF(fun _ _=>True)).
Proof.
apply(body_ok F YlmC 20 _ _ _ _ _(YlmD F)YlmE eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold YlmC;hwalk;try assumption;unfold Ylm9,list_fee in*;try solve[apply Hx;unfold after,YlmF in*;lia].
all:first[apply Hr;[unfold after,YlmF in*;lia|exact Logic.I]|idtac].
all:match goal with H:Ylm5 _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
End QdqZ.

Module Qdqa.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqF QdqG.

Import QdqQ Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR QkL QdqX QdqY QdqZ.

 
 
Definition soft(n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->(Yl36 w ->Yl36 w') ->kr v w' k.
Lemma YlmH F f ps body sh n:FLOOKUP Yi f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f(Ygo n) ->@spec_ok F f(soft n).
Proof.
intros D Fl C ps' body' sh' D' s w vs kx kr M W L Sh(Hx&Hr)r t k E Nt K.
pose proof(C ps' body' sh' D' s w vs(fun k=>k<=n)(fun _ _ k=>k<=n)M W L Sh(conj(fun _ h=>h)(fun _ _ _ h _=>h))r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' &W' &Le);exists w';split;[exact W'|apply Hr;[exact Le|]].
rewrite D in D';injection D' as<- <- <-;intro Hw.
exact(proj1(Yl38 t _ W')(proj2(YhK body s t _ Fl M(proj2(Yl38 s w W)Hw)E eq_refl))).
Qed.
Ltac soften:=eapply YlmH;[vm_compute;reflexivity|vm_compute;reflexivity|flat].




















 
Definition YlmI:prog 64:=site Ykqh payload.
Definition YlmJ:prog 64:=site Ykqi payload.
Definition loop_part(p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition round_fee:N:=29416829397100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)YlmF(fun _ _=>True))].
Lemma YlmK F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(YlmG F)|exact specs_nil]. Qed.
Lemma YlmL F(s:state 64 F):mapped s ->has_heap s ->Qc9.YbL s(loop_part YlmI)round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(YlmK F)M(YkP3 s)_).
intros w W;pose proof(proj1(Yl38 s w W)H)as Hw.
let v:=eval vm_compute in(loop_part YlmI)in change(loop_part YlmI)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold YlmF in*;unfold after in*;try lia.
Qed.
Definition tx_fee:N:=Eval vm_compute in YllC(Ykqj YlmI) (loop_part YlmI)round_fee.
Lemma YlmM F(s:state 64 F):mapped s ->has_heap s ->Qc9.YbL s YlmI tx_fee.
Proof.
intros M H;destruct Ykql as(L1&A1&_).
assert(Sh:YlmI=While(Ykqj YlmI) (loop_part YlmI))by(vm_compute;reflexivity).
assert(Bd:loop_part YlmI=counted_call(strlit "htr_pbytes") (Ykqk YlmI)i_key)by(vm_compute;reflexivity).
change tx_fee with(YllC(Ykqj YlmI) (loop_part YlmI)round_fee).
rewrite Sh at 1;refine(YllD _ _ round_fee has_heap(fun _ h=>h)_(fun u Mu Hu=>YlmL F u Mu Hu)_ s M H).
- vm_compute;reflexivity.
- rewrite Bd;apply(YkpY YRN(strlit "htr_pbytes")_ i_key(Var Local Ykqf)32 2);[exact YkpR|exact YkqW|exact A1|reflexivity|].
intros a z Ma Ha Run;split.
+rewrite<-Bd in Run;exact(proj2(YhK(loop_part YlmI)a z None ltac:(vm_compute;reflexivity)Ma Ha Run eq_refl)).
+refine(YkpZ _ _ _ _ _ _ _ Run);vm_compute;reflexivity.
Qed.
Definition wd_extra:N:=Eval vm_compute in match leaf_loop_fee(Ykqj YlmJ) (loop_part YlmJ)with Some n=>n|None=>0 end.
Definition wd_fee:N:=Eval vm_compute in YI YlmJ+wd_extra.


Print tx_fee. Print wd_fee.
End Qdqa.

Module Qdqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qav QbK Qaf Qbl Qa3K Qa7 QsO.
Import Parameters SourceSemantics.
Import Qau Qa9M Qa9N Qa02 Qp8 Qk2 QjX Qvt QG.
Local Opaque Yi evaluate Yh.
Import QcT Qc9 QaE Qgk Qfp Qae.
Import panProps.
Import Qaa Qab Qeg QdNk QdNl QdNn.
Open Scope N_scope.
 
Local Transparent Yh.
Definition Y4h:=site Ykqh payload.
Definition YlmN(p:prog 64):bool:=match p with While _(Seq(panLang.Call _ f _)_)=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition outside_hash f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"htr_new_payload_request";"htr_payload"])).
Example tx_loop_body_marked:YlmN Y4h=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Example hash_exclusions:forallb(YaG YlmN outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlmO:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlmP:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(Yh guestFn_htr_payload,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Y4h.
Definition YlmQ {F} (p:prog 64) (s:state 64 F):=forall u,reached p s Y4h u ->Y8 u.
Definition YlmR {F} p:=forall s:state 64 F,mapped s ->Y8 s ->YlmQ p s.
Definition no_hash:=excludes_site YlmN outside_hash.
Lemma YlmS {F} p(s:state 64 F):code s=Yi ->no_hash p=true ->YlmQ p s.
Proof.
intros C E u R;pose proof(YaT _ _ hash_exclusions _ _ _ _ C E R)as Off;rewrite tx_loop_body_marked in Off;discriminate Off.
Qed.
Lemma YlmT {F} p(s:state 64 F):YlmN p=false ->
(forall q u,child_run p s q u ->YlmQ q u) ->YlmQ p s.
Proof.
intros Off Step u R;destruct(Ya2 _ _ _ _ R)as[(-> & ->)|(a&b&A&B)].
- rewrite tx_loop_body_marked in Off;discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma YlmU {F} p:no_hash p=true ->@YlmR F p.
Proof. intros Q s M _;apply YlmS;[exact(proj1 M)|exact Q]. Qed.
Lemma YlmV {F} k sh e p:@YlmR F p ->@YlmR F(Dec k sh e p).
Proof.
intros Path s M A;apply YlmT;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma YlmW {F} a b:@YlmR F a -> @YlmR F b ->
(forall s t:state 64 F,mapped s ->Y8 s ->evaluate(a,s)=(None,t) ->Y8 t) ->
@YlmR F(Seq a b).
Proof.
intros L R Keep s M A;apply YlmT;[reflexivity|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply YQ;eassumption|eapply Keep;eassumption].
Qed.
Lemma YlmX {F} a b:@YlmR F a ->no_hash b=true ->@YlmR F(Seq a b).
Proof.
intros Left Right s M A;apply YlmT;[reflexivity|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply YlmS;[exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))|exact Right].
Qed.
Lemma YlmY {F} k sh f args p:YlmN(DecCall k sh f args p)=false ->outside_hash f=true ->
@YaD4 F f -> @YlmR F p ->@YlmR F(DecCall k sh f args p).
Proof.
intros Mk Off Keep Path s M A;apply YlmT;[exact Mk|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply YlmS;[exact(proj1 M)|exact(Yeq _ _ hash_exclusions _ _ _ _ _ _(proj1 M)E Off)]end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&Cl);rewrite(proj1 M)in L end.
apply Path.
+match goal with E:evaluate(_,?entry)=_|- _=>exact(YQ _ entry _ _ E M)end.
+match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L(dec_clock s)z v M A E)end.
Qed.
Local Transparent Y4h.
Lemma YlmZ:exists g b,Y4h=While g b/\no_hash b=true/\arena_check Yy0 b=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
 
Lemma Ylma {F}:@YlmR F Y4h.
Proof.
intros s M A u R;destruct YlmZ as(g&b&Eq&Off&Chk);rewrite Eq in R.
assert(I:forall q v,reached(While g b)s q v ->(q=While g b/\Y8 v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ax)|Ex];[|right;exact(YC7 _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;exact Off|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_|- _=>refine(YvZ Yy0 YIj _ Chk(dec_clock x)v r Mx Ax E _);destruct K as[->| ->];exact Logic.I end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|].
exfalso;rewrite<-Eq in Q;revert Q;vm_compute;discriminate.
Qed.
Local Opaque Y4h.
Lemma Ylmb {F} f args ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->@YlmR F body ->@YlmR F(panLang.Call(Some(None,None))f args).
Proof.
intros Decl Body s M A;apply YlmT;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
apply Body;assumption.
Qed.
Lemma Ylmc {F} f ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->arena_check Yy0 body=true ->@YaD4 F f.
Proof.
intros D C vs p ls sh L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exact(YvZ Yy0 YIj _ C(set_locals ls s)t(Some(panSem.Return v))M A E Logic.I).
Qed.
Lemma mark_lookup:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac route_step:=first[apply YlmV
|eapply YlmY;[reflexivity|vm_compute;reflexivity|first[apply Yafa|exact(Ylmc _ _ _ _ mark_lookup ltac:(vm_compute;reflexivity))]|]
|eapply YlmW;[apply YlmU;vm_compute;reflexivity| |intros st fin M A E;refine(YvZ Yy0 YIj _ _ st fin None M A E Logic.I);vm_compute;reflexivity]].
Lemma Ylmd {F}:@YlmR F(Yh guestFn_htr_payload).
Proof.
unfold Yh;cbn[guestFn_htr_payload body];repeat route_step.
eapply YlmX;[exact(@Ylma F)|vm_compute;reflexivity].
Qed.
Lemma Ylme {F}:@YlmR F(Yh guestFn_htr_new_payload_request).
Proof.
unfold Yh at 1;cbn[guestFn_htr_new_payload_request body];do 2 route_step.
eapply YlmX;[eapply Ylmb;[exact YlmP|exact(@Ylmd F)]|vm_compute;reflexivity].
Qed.
Ltac main_step:=first[apply YlmV
|eapply YlmX;[eapply Ylmb;[exact YlmO|exact(@Ylme _)]|vm_compute;reflexivity]
|eapply YlmY;[reflexivity|vm_compute;reflexivity|apply Yafa|]
|eapply YlmW;[apply YlmU;vm_compute;reflexivity| |first[apply YbKp|intros st fin M A E;refine(YvZ Yy0 YIj _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Lemma Ylmf {F}:@YlmR F YnD.
Proof. unfold YnD,Yo7;cbn[guestFn_main body];repeat main_step. Qed.
Lemma Ylmg {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->YlmQ Yo7 s.
Proof.
intros M Base;change Yo7 with(Seq YfX YnD);apply YlmT;[reflexivity|].
intros q u St;inversion St;subst.
- apply YlmS;[exact(proj1 M)|vm_compute;reflexivity].
- apply Ylmf;[eapply YQ;eassumption|eapply YxV;eassumption].
Qed.
Theorem Ylmh {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Y4h u ->Y8 u.
Proof.
intros M Base;revert u;change(YlmQ QG.entry_call s);apply YlmT;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
exact(Ylmg(set_locals ls(dec_clock s))M Base).
Qed.
Theorem Ylmi {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Y4h u ->has_heap u.
Proof.
intros M Base R;destruct(Ylmh s u M Base R)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
End Qdqb.

Module Qdqc.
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
Import Qg1 QU Qdl QT QN Qk2 Qa1 Qc2 QQ Qit QqA QaP Qhu Qay Qeg Qa0 QaZ Qaa Qa3 QdNi Qyi Qds QdNj QdNk QJ Qab QaN QaHr Qa06 Qa05 Qx3 QdNl QdNm QdNn.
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
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 QfG QdNo QdNe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import Qgq QNY Qa04 QoW QdqB QdqC QGz QdqD Qa6q QNr QdqE Qqt QdqG.


Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.

Import QdLK QJ Qaa Qav Qae QeS Qgk Qfp QdNc QdSH Qcz QdqW QdqR Qdqa Qdqb QdqF QdqU QdqV Qlh Qau Qaj.
 
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some tx_fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaX fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):YiY root start(YaX fast_leaves).
Proof. intros f ps p sh n D Q;apply Yfi;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Lemma tx_loop_reached:Yb2 QG.entry_call start YlmI tx_fee.
Proof. intros s r t k R M;exact(YlmM F s M(Ylmi start s Ms Base R)r t k). Qed.
Lemma payload_reached:Yb2 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YWx _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=tx_fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Yfi;change(leaf_loop_fee(Ykqj YlmJ) (loop_part YlmJ)=Some price)in P.
exact(root_loop(Ykqj(site Ykqi payload))_(Ykqk(site Ykqi payload))_ price YkqX(proj2(proj2(proj2 Ykql)))P).
Qed.
Definition thin_prices:=outer_prices total_requests|+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:YiY QG.entry_call start(YaX thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaX,thin_prices,outer_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykr6 as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Yfi,requests_work. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N3];[congruence|].
apply Yfi;exact(Yd5M _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match YdJ(YaX thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:phase_ok Merkle thin_merkle.
Proof.
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as B.
refine(YNN _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.


Print thin_payload_fee. Print thin_merkle.
End Qdqc.

Module Qdqd.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaD Qaw QaP QaO QaG QZ Qad QvH Qaf QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QiY Qcv QfQ QfM Qcq Qn1 Qab QaK QfO QaV Qfl QdLo QaF5 QgT QbW Qac Qhq QbH Qi0 Qag Qaa Qau Qde Qcn Qai QaM Qcf QvD QAk QuO QnM QhV QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qja Qqs Qij QeM QeO Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QyV Qzh QdLU QdLQ QsD QmH QSw Qlh QdMX.

Import QsO QoV QaZ Qae Qcz Qav Qgk Qfp QdMf Qld QdMN QxA QxB QdNa QdNb.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSM QdPE QdLN Qa4y.
 
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Theorem hashes_heap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YJM u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y8 u).
{ refine(YkR hashes_mark start u YJM 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
unfold Qgk.room,QeS.Ysq;rewrite Ph;cbn[ValWord];change(w2n Qae.Yz)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016<? 2952790016-w2n h)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:YjF YJM hashes_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(YkgQ _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
End Qdqd.

Module Qdqe.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF QxB QdLB QdZM QdZP QdZR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Definition item_split:spec:=fun vs w kx kr=>(forall k,k<=item_cost ->kx k) /\
forall a b c d w' k,k<=item_cost ->(a=n2w 1 \/k<=1500) ->kr(panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d])w' k.
Lemma item_decl:YlI(strlit "rlp_item") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_item)quad.
Proof. look_up. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygo,priced].
Theorem item_split_ok F:@spec_ok F(strlit "rlp_item")item_split.
Proof.
apply(body_ok F list_table 60 _ _ _ _ _(list_table_ok F)item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost in*;
try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[apply Hx;unfold item_cost,count_steps,count_base in*;lia].
all:try solve[apply Hr;[unfold item_cost,count_steps,count_base in*;lia|first[left;reflexivity|right;lia]]].
all:tests;numbers;lia.
Qed.

Local Transparent Yi guestAst.
Lemma fixed_item_decl:YlI(strlit "tx_fixed_bytes") [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One.
Proof. look_up. Qed.
Lemma scalar_item_decl:YlI(strlit "tx_scalar_item") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma list_item_decl:YlI(strlit "tx_list_item") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One]).
Proof. look_up. Qed.
Lemma scalar_word_decl:YlI(strlit "tx_scalar_word") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One);(strlit "envcode",One)] (Yh guestFn_tx_scalar_word)One.
Proof. look_up. Qed.
Lemma scalar_wide_decl:YlI(strlit "tx_scalar_u256") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_tx_scalar_u256)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
 
Definition slot_read(vs:list(panSem.v 64)):Prop:=match vs with panSem.Val(Word arr)::panSem.Val(Word i)::_=>ordinaryDomain(arr+i*n2w 16)%w/\ordinaryDomain(arr+(i*n2w 16+n2w 8))%w|_=>False end.
Definition field(dear cheap:N) (P:panSem.v 64 ->Prop):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\
forall v w' k,k<=cheap ->slot_read vs ->P v ->kr v w' k.
Definition field_cost:N:=item_cost+20000.
Definition item_specs:specs:=[(strlit "rlp_item",item_split)].
Lemma item_specs_ok F:@specs_ok F item_specs.
Proof. apply specs_cons;[apply item_split_ok|apply specs_nil]. Qed.
Ltac field_pay Hx Hr:=unfold after,field_cost in*;first[apply Hx;lia|apply Hr;[lia|first[assumption|split;assumption]|first[exact I|idtac]]].
Ltac iwalk:=repeat first[progress lwalk|progress unfold item_split,field].
Lemma kind_cheap(a:word 64)k:(a=n2w 1 \/k<=1500) ->(if word_cmp NotEqual a(n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->k<=1500.
Proof. intros[->|L]H;[vm_compute in H;discriminate H|exact L]. Qed.
Ltac kinds:=repeat match goal with H:?a=n2w 1 \/_,G:(if word_cmp NotEqual ?a(n2w 0)then _ else _)=n2w 0|- _=>pose proof(kind_cheap _ _ H G);clear H end.
Theorem fixed_item_ok F:@spec_ok F(strlit "tx_fixed_bytes") (field field_cost 2000(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)fixed_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_fixed_bytes,item_specs;cbn[Yh body].
iwalk;kinds;field_pay Hx Hr.
Qed.
Theorem list_item_ok F:@spec_ok F(strlit "tx_list_item") (field field_cost field_cost(fun _=>True)).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)list_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_list_item,item_specs;cbn[Yh body].
iwalk;field_pay Hx Hr.
Qed.
Definition scalar_field(dear cheap:N):spec:=fun vs w kx kr=>(forall k,k<=dear ->kx k) /\
forall p n w' k,k<=cheap ->slot_read vs ->kr(panSem.RStruct[ValWord p;ValWord n])w' k.
Theorem scalar_item_ok F:@spec_ok F(strlit "tx_scalar_item") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_item,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "tx_scalar_item",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YY6(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YkS2|apply specs_nil]]. Qed.
Theorem scalar_wide_ok F:@spec_ok F(strlit "tx_scalar_u256") (field field_cost 12000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_wide_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YY6]in*;field_pay Hx Hr.
Qed.
Theorem scalar_word_ok F:@spec_ok F(strlit "tx_scalar_word") (field field_cost 5000(fun _=>True)).
Proof.
apply(body_ok F scalar_specs 60 _ _ _ _ _(scalar_specs_ok F)scalar_word_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|[[e]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
repeat first[progress iwalk|progress unfold scalar_field];try solve[field_pay Hx Hr].
match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;
rewrite<-(n2w_w2n n);set(m:=w2n n)in*;clearbody m;rename H into M8 end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "j") (strlit "v")m 60 4000))end.
{ exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx;unfold after,field_cost in*;lia|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[field_pay Hx Hr].
exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
- lwalk;field_pay Hx Hr.
Qed.
End Qdqe.

Module Qdqf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF QxB QdLB QdZM QdZP QdZR Qdnz Qdqe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Local Transparent Yi guestAst.
Lemma slices_decl:YlI(strlit "rlp_list_to_slices") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_to_slices) (Comb[One;One]).
Proof. look_up. Qed.
Lemma hashes_decl:YlI(strlit "decode_blob_hashes") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_blob_hashes) (Comb[One;One]).
Proof. look_up. Qed.
Lemma access_decl:YlI(strlit "decode_access_list") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_access_list) (Comb[One;One]).
Proof. look_up. Qed.
Lemma authorizations_decl:YlI(strlit "decode_authorizations") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_authorizations) (Comb[One;One]).
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition walk_state(E:env)x p c a0(l:env) (_:world) (a:N):Prop:=exists i,inside p(16*i) /\l=upd x(ValWord(n2w i))E/\a<=a0+c*i.
Definition slots_most:N:=1944059872.
Lemma few_slots p i:inside p(16*i) ->i+1<slots_most.
Proof. intro In;pose proof(Y7k _ _ In)as Top;unfold Yi7,slots_most in*;lia. Qed.
Lemma pair_words(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b,v=panSem.RStruct[ValWord a;ValWord b].
Proof.
destruct v as[?|vs|? ?];try discriminate;cbn[shape_of];intro H;injection H as H.
destruct vs as[|a[|b[|? ?]]];try discriminate H;injection H as A B.
destruct a as[[a]|?|? ?];try discriminate A;destruct b as[[b]|?|? ?];try discriminate B;do 2 eexists;reflexivity.
Qed.
Ltac pairs:=match goal with H:shape_of ?v=Comb[One;One] |- _=>let E:=fresh "E" in destruct(pair_words v H)as(? & ? &E);first[is_var v;subst v|injection E as E;subst];clear H;cbv iota beta end.
Definition copy_most:N:=Eval vm_compute in copy_price[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 32)].
Ltac short_copy:=match goal with H:_<=copy_price ?v|- _=>closed_last v;change(copy_price v)with copy_most in H end.
Definition list_specs:specs:=[(strlit "rlp_item",item_split);(strlit "rlp_list_to_slices",Ygo slices_cost);(strlit "alloc",Ygo 84);(strlit "memcpy",guarded fits copy_price YkPg);
(strlit "tx_fixed_bytes",field field_cost 2000(fun _=>True));(strlit "tx_list_item",field field_cost field_cost(fun _=>True));
(strlit "tx_scalar_word",field field_cost 5000(fun _=>True));(strlit "tx_scalar_u256",field field_cost 12000(fun _=>True))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
apply specs_cons;[apply item_split_ok|].
apply specs_cons;[exact(Yy1 F _ _ _ _ _ slices_decl(slices_price F))|].
apply specs_cons;[apply(QK8.fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply YkPj|].
apply specs_cons;[apply fixed_item_ok|apply specs_cons;[apply list_item_ok|apply specs_cons;[apply scalar_word_ok|apply specs_cons;[apply scalar_wide_ok|apply specs_nil]]]].
Qed.
Ltac mwalk:=repeat first[pairs|progress iwalk|open_guard|settle|short_copy].
Ltac take Hx:=apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;apply Hx|reduce;split;intro G].
Ltac walk_array name i c:=match goal with|- goes _ _(While _ _) ?E _ ?a _ _ _ _=>match E with context[(name,panSem.RStruct[panSem.Val(Word ?x);_])]=>
apply(Yfk(walk_state E i x c a));[exists 0;split;[left;reflexivity|split;[reflexivity|lia]]|]end end.
Ltac next_element In i:=exists(i+1);split;[first
[match goal with S:slot_read(panSem.Val(Word ?x)::panSem.Val(Word(n2w i))::_) |- inside ?x _=>exact(next_slice x i In(proj1 S) (proj2 S))end
|match goal with A:ordinaryDomain(?x+n2w i*n2w 16)%w,B:ordinaryDomain(?x+(n2w i*n2w 16+n2w 8))%w|- inside ?x _=>exact(next_slice x i In A B)end]
|split;[rewrite(plus_one i);reflexivity|]].
Local Opaque item_cost slices_cost.
Definition hash_step:N:=2600+copy_most.
Definition hashes_price:N:=slices_cost+field_cost+3000+hash_step*slots_most.
Theorem hashes_work F:@Ycm F YI(Yh guestFn_decode_blob_hashes)hashes_price.
Proof.
refine(Ytw F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=hashes_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=hashes_price).
assert(Hx:forall k,k<=hashes_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=hashes_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=hashes_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_blob_hashes,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,hashes_price in*;lia).
walk_array(strlit "lst") (strlit "i")hash_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+hash_step<=slices_cost+1000+hash_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,hashes_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,hashes_price,hash_step in*;lia).
all:try(apply Hr;unfold after,hashes_price,hash_step in*;lia).
next_element In i;unfold after,hash_step in*;lia.
Qed.
Definition record_step:N:=item_cost+2*slices_cost+2*field_cost+10000+hash_step*slots_most.
Definition records_price:N:=slices_cost+3000+record_step*slots_most.
Theorem records_work F:@Ycm F YI(Yh guestFn_decode_access_list)records_price.
Proof.
refine(Ytw F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=records_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=records_price).
assert(Hx:forall k,k<=records_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=records_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=records_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_access_list,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,records_price in*;lia).
walk_array(strlit "lst") (strlit "i")record_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+record_step<=slices_cost+1000+record_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,records_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,field_cost in*;lia).
all:try(apply Hr;unfold after,records_price,record_step in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=b+item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l u' e(j&In' & -> &Pay');clear G;pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=b+item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,records_price,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,records_price,record_step,hash_step in*;lia).
1:{ next_element In' j;unfold after,hash_step in*;lia. }
next_element In i;unfold after,record_step,hash_step in*;lia.
Qed.
Definition grant_step:N:=item_cost+slices_cost+field_cost+60000.
Definition grants_price:N:=slices_cost+3000+grant_step*slots_most.
Theorem grants_work F:@Ycm F YI(Yh guestFn_decode_authorizations)grants_price.
Proof.
refine(Ytw F list_specs 60 _[strlit "p";strlit "len"]_(list_specs_ok F)_).
intros vs w L;destruct vs as[|p[|len[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grants_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=grants_price).
assert(Hx:forall k,k<=grants_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=grants_price ->kr v w' k)by(intros ? ? k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grants_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_decode_authorizations,list_specs;cbn[Yh body].
mwalk;try(apply Hx;unfold after,grants_price in*;lia).
walk_array(strlit "lst") (strlit "i")grant_step.
intros l u b(i&In& -> &Pay);pose proof(few_slots _ _ In)as Few.
assert(Room:b+grant_step<=slices_cost+1000+grant_step*slots_most)by(unfold after in*;nia).
take Hx;[unfold after,grants_price in*;lia| |].
all:mwalk;try(apply Hx;unfold after,grants_price,grant_step,field_cost in*;lia).
all:try(apply Hr;unfold after,grants_price,grant_step in*;lia).
all:next_element In i;unfold after,grant_step in*;lia.
Qed.
End Qdqf.

Module Qdqg.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF QxB QdLB QdZM QdZP QdZR Qdnz Qdqe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qdqf QJ Qaa Qgk Qfp QdSH.
 
Definition list_loop(p:prog 64):prog 64:=match p with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq w _)))=>w|_=>panLang.Skip end.
Definition loop_test(p:prog 64):exp 64:=match p with While g _=>g|_=>Const(n2w 0)end.
Definition loop_round(p:prog 64):prog 64:=match p with While _ q=>q|_=>panLang.Skip end.
Definition records_round:=loop_round(list_loop(Yh guestFn_decode_access_list)).
Definition grants_round:=loop_round(list_loop(Yh guestFn_decode_authorizations)).
Definition records_test:=loop_test(list_loop(Yh guestFn_decode_access_list)).
Definition grants_test:=loop_test(list_loop(Yh guestFn_decode_authorizations)).


Local Opaque item_cost slices_cost.
 
Ltac parts:=match goal with|- context[EL ?i ?l] =>destruct(EL i l)as[[?]|?|? ?];cbv iota beta end.
Ltac rwalk:=repeat first[progress mwalk|parts].
Theorem record_work F:@Ycm F YI records_round record_step.
Proof.
refine(Ytw F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=record_step).
assert(Hx:forall k,k<=record_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=record_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=record_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold records_round,list_loop,loop_round,guestFn_decode_access_list,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,record_step,field_cost in*;lia).
match goal with|- goes _ _ _ _ _ ?t _ _ _ _=>assert(Start:t<=item_cost+2*slices_cost+field_cost+4000)by(unfold after in*;lia);revert Start;generalize t;intros t0 Start end.
walk_array(strlit "slots") (strlit "j")hash_step.
intros l9 u' e(j&In' & -> &Pay');pose proof(few_slots _ _ In')as Few'.
assert(Room':e+hash_step<=item_cost+2*slices_cost+field_cost+4000+hash_step*slots_most)by nia.
take Hx;[unfold after,record_step in*;lia| |].
all:mwalk;try(apply Hx;unfold after,record_step,hash_step in*;lia).
next_element In' j;unfold after,hash_step in*;lia.
Qed.
Theorem grant_work F:@Ycm F YI grants_round grant_step.
Proof.
refine(Ytw F list_specs 60 _(List.map strlit["i";"recs";"lst"])_(list_specs_ok F)_).
intros vs w L;destruct vs as[|i[|recs[|lst[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=grant_step).
assert(Hx:forall k,k<=grant_step ->kx k)by(intros k H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=grant_step)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=grant_step)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
unfold grants_round,list_loop,loop_round,guestFn_decode_authorizations,list_specs;cbn[Yh body].
rwalk;try(apply Hx;unfold after,grant_step,field_cost in*;lia).
Qed.
 
End Qdqg.

Module Qdqh.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF QxB QdLB QdZM QdZP QdZR Qdnz Qdqe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qdqf.
 
Local Opaque item_cost.
Theorem wide_work F:@Ycm F YI(Yh guestFn_tx_scalar_u256)field_cost.
Proof.
refine(Ytw F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_tx_scalar_u256,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YY6]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Ycm F YI(Yh guestFn_tx_scalar_word)field_cost.
Proof.
refine(Ytw F scalar_specs 60 _(List.map strlit["arr";"i";"maxb";"envcode"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|e0[|? ?]]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?];destruct e0 as[[e]|?|? ?].
all:unfold guestFn_tx_scalar_word,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;
rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "j") (strlit "v")len8 60 4000))end;
[exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G];
[apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End Qdqh.

Module Qdqi.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF QxB QdLB QdZM QdZP QdZR Qdnz Qdqe.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QbS QcV Qdqf QJ Qaa Qvx QkJ QEM QTQ Qqt Qav Qgk Qfp QLC QdSH Qdqg QdSJ QdLE QdLN QdMc Qa4y QsO QdSK Qdqh QdPF QdPG Qld QdNc.
 
Local Open Scope hol_string_scope.
Import QdZR Qdnz Qdqe Qdqf Qdqg Qdqh.
Definition decode_rate:N:=Eval vm_compute in(YI(While records_test records_round)+record_step)/32+1.
Definition list_prices:=YaX(Ykfw|+ (strlit "tx_scalar_u256",field_cost) |+ (strlit "tx_scalar_word",field_cost)).
Definition loop_marks(n:N) (p:prog 64):option N:=match p with While _ _=>Some n|_=>None end.
Definition records_flat:N:=Eval vm_compute in 2*YI(While records_test records_round)+record_step.
Definition grants_flat:N:=Eval vm_compute in 2*YI(While grants_test grants_round)+grant_step.
Definition loop_quote C l n p:=QLC.paid_quote C(Ymv list_prices 0)list_prices(Ycq l) (loop_marks n)400%nat p.
Definition known(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition records_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)).
Definition grants_paid:N:=Eval vm_compute in known(loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)).
Definition rlp_rates:=[(strlit "decode_access_list",records_paid);(strlit "decode_authorizations",grants_paid)].
Definition rlp_paid:N:=Eval vm_compute in known(loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)).
Definition wrapper_quote l:=rate_quote(Ymv list_prices 0)list_prices(Ycq l)400%nat(Yh guestFn_decode_transaction).
Definition transaction_paid:N:=Eval vm_compute in known(wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]).
Definition scan_known:N:=Eval vm_compute in scan_price.
Definition versioned_test:=fst Yaly.
Definition versioned_round:=snd Yaly.
Definition round_paid:N:=Eval vm_compute in known(loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round).
Definition round_rate:N:=Eval vm_compute in(YI(While versioned_test versioned_round)+round_paid)/400+1.
Definition rounds_flat:N:=Eval vm_compute in 2*YI(While versioned_test versioned_round)+round_paid.
Definition hashes_rate:N:=Eval vm_compute in decode_rate+round_rate.
Definition hashes_flat:N:=Eval vm_compute in known(loop_quote hashes_rate[]rounds_flat YJM).

Local Opaque list_prices.
Lemma list_prices_sound F:@Yds F list_prices.
Proof.
Local Transparent list_prices.
unfold list_prices.
refine(YmM _ _ _ _ _ _ _ scalar_word_decl(word_work F)).
exact(YmM _ _ _ _ _ _(Ykfx F)scalar_wide_decl(wide_work F)).
Qed.
Local Opaque list_prices.
Strategy expand[loop_quote wrapper_quote].
Example round_floors:floor_ok records_round=true/\floor_ok grants_round=true/\floor_ok versioned_round=true/\floor_ok Yl3b=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Ykks:YI(While records_test records_round)+record_step<=decode_rate*32/\YI(While grants_test grants_round)+grant_step<=decode_rate*96/\
YI(While versioned_test versioned_round)+round_paid<=round_rate*400.
Proof. repeat split;vm_compute;discriminate. Qed.
Example quotes_checked:loop_quote decode_rate[]records_flat(Yh guestFn_decode_access_list)=Some records_paid/\
loop_quote decode_rate[]grants_flat(Yh guestFn_decode_authorizations)=Some grants_paid/\
loop_quote decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)=Some rlp_paid/\
wrapper_quote[(strlit "decode_transaction_rlp",rlp_paid)]=Some transaction_paid/\
loop_quote decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round=Some round_paid/\
loop_quote hashes_rate[]rounds_flat YJM=Some hashes_flat.
Proof. Local Transparent list_prices. vm_compute;repeat split;reflexivity. Qed.
Local Opaque list_prices.
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma list_env:YiY root start list_prices.
Proof. intros f ps body sh n D Q;exact(Yfi _ _ _ _(list_prices_sound F _ _ _ _ _ D Q)). Qed.
Lemma loop_quote_ok C l n p k q:Yeh C root start(Ycq l) ->marked_regions(loop_marks n)p=[(q,n)] \/marked_regions(loop_marks n)p=[] ->
Yb7 C root start q n ->loop_quote C l n p=Some k ->Yb7 C root start p k.
Proof.
intros Rt Rg Q E;refine(QLC.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWv _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;destruct Rg as[Rg|Rg];rewrite Rg in In;[destruct In as[Eq|[]];injection Eq as<- <-;exact Q|destruct In].
Qed.
Lemma paid_unmarked C l n p k:Yeh C root start(Ycq l) ->marked_regions(loop_marks n)p=[] ->loop_quote C l n p=Some k ->Yb7 C root start p k.
Proof.
intros Rt Rg E;refine(QLC.paid_quote_ok C _ _ _ _ root start(fun p n H=>YWv _ _ _ 0 list_env p n H)list_env Rt 400%nat p k _ E).
intros q0 m In;rewrite Rg in In;destruct In.
Qed.
Lemma records_loop_paid:Yb7 decode_rate root start(While records_test records_round)records_flat.
Proof.
refine(Yl35 0 decode_rate 32 root start records_test records_round record_step(proj1 round_floors)ltac:(lia)
(YzW 0 root start records_round record_step(proj1 round_floors) (Yfi _ _ _ _(record_work F))) (proj1 Ykks)_).
intros s v r u _ M H _ _ E R;exact(Yl3S F(dec_clock s)r u M H E R).
Qed.
Lemma grants_loop_paid:Yb7 decode_rate root start(While grants_test grants_round)grants_flat.
Proof.
refine(Yl35 0 decode_rate 96 root start grants_test grants_round grant_step(proj1(proj2 round_floors))ltac:(lia)
(YzW 0 root start grants_round grant_step(proj1(proj2 round_floors)) (Yfi _ _ _ _(grant_work F))) (proj1(proj2 Ykks))_).
intros s v r u _ M H _ _ E R;exact(Yl3T F(dec_clock s)r u M H E R).
Qed.
Lemma records_ok:Yb7 decode_rate root start(Yh guestFn_decode_access_list)records_paid.
Proof. exact(loop_quote_ok decode_rate[]records_flat(Yh guestFn_decode_access_list)records_paid(While records_test records_round) (no_rate _ _ _) (or_introl eq_refl)records_loop_paid(proj1 quotes_checked)). Qed.
Lemma grants_ok:Yb7 decode_rate root start(Yh guestFn_decode_authorizations)grants_paid.
Proof. exact(loop_quote_ok decode_rate[]grants_flat(Yh guestFn_decode_authorizations)grants_paid(While grants_test grants_round) (no_rate _ _ _) (or_introl eq_refl)grants_loop_paid(proj1(proj2 quotes_checked))). Qed.
Lemma rlp_ok:Yb7 decode_rate root start(Yh guestFn_decode_transaction_rlp)rlp_paid.
Proof.
assert(Rt:Yeh decode_rate root start(Ycq rlp_rates))by exact(YkoU _ _ _ _ _ _ _ _ _ access_decl(YkoU _ _ _ _ _ _ _ _ _ authorizations_decl(no_rate _ _ _)grants_ok)records_ok).
refine(paid_unmarked decode_rate rlp_rates 0(Yh guestFn_decode_transaction_rlp)rlp_paid Rt eq_refl(proj1(proj2(proj2 quotes_checked)))).
Qed.
Lemma transaction_rlp_decl:YlI(strlit "decode_transaction_rlp") [(strlit "p",One);(strlit "len",One)] (Yh guestFn_decode_transaction_rlp)One.
Proof. Local Transparent Yi guestAst. look_up. Qed.
Local Opaque Yi guestAst.
Lemma transaction_ok:Yb7 decode_rate root start(Yh guestFn_decode_transaction)transaction_paid.
Proof.
refine(YkgU decode_rate _ _ _ root start(fun p n H=>YWv _ _ _ 0 list_env p n H)list_env(YkoU _ _ _ _ _ _ _ _ _ transaction_rlp_decl(no_rate _ _ _)rlp_ok)400%nat _ _(proj1(proj2(proj2(proj2 quotes_checked))))).
Qed.
Lemma round_ok:Yb7 decode_rate root start versioned_round round_paid.
Proof.
refine(loop_quote_ok decode_rate[(strlit "decode_transaction",transaction_paid)]scan_known versioned_round round_paid Yl3b(YkoU _ _ _ _ _ _ _ _ _ transaction_decl(no_rate _ _ _)transaction_ok) (or_introl eq_refl)
(YzW _ root start Yl3b scan_known(proj2(proj2(proj2 round_floors))) (Yfi _ _ _ _ _)) (proj1(proj2(proj2(proj2(proj2 quotes_checked)))))).
pose proof(Yl3j F)as H;change scan_price with scan_known in H;exact H.
Qed.
Lemma grows_room(s u:state 64 F):has_heap s ->has_heap u ->YVR(globals u)+400<=YVR(globals s) ->room u+400<=room s.
Proof.
intros(a&h&H&_&U)(b&g&G&_&V);unfold YVR;rewrite H,G;cbn[ValWord].
rewrite(proj2(N.leb_le _ _)U),(proj2(N.leb_le _ _)V),(YDg s h H U),(YDg u g G V);lia.
Qed.
Lemma rounds_ok:Yb7 hashes_rate root start(While versioned_test versioned_round)rounds_flat.
Proof.
refine(Yl35 decode_rate round_rate 400 root start versioned_test versioned_round round_paid(proj1(proj2(proj2 round_floors)))ltac:(lia)round_ok(proj2(proj2 Ykks))_).
intros s v r u _ M H _ _ E R.
destruct(YhK versioned_round(dec_clock s)u r(proj1(proj2(proj2 round_floors)))M H E ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room s u H Hu(Ykwc(dec_clock s)u r R(proj1 M)E)).
Qed.
Theorem hashes_ok:Yb7 hashes_rate root start YJM hashes_flat.
Proof. exact(loop_quote_ok hashes_rate[]rounds_flat YJM hashes_flat(While versioned_test versioned_round) (no_rate _ _ _) (or_introl eq_refl)rounds_ok(proj2(proj2(proj2(proj2(proj2 quotes_checked)))))). Qed.
End Paid.

Print hashes_rate. Print hashes_flat.
End Qdqi.

Module Qdqj.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaD Qaw QaP QaO QaG QZ Qad QvH Qaf QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QiY Qcv QfQ QfM Qcq Qn1 Qab QaK QfO QaV Qfl QdLo QaF5 QgT QbW Qac Qhq QbH Qi0 Qag Qaa Qau Qde Qcn Qai QaM Qcf QvD QAk QuO QnM QhV QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qja Qqs Qij QeM QeO Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Import string.
Import QTQ QEM Qc2 QAQ QbK QnU QQi Qqf Q5z Q6D QFQ QyV Qzh QdLU QdLQ QsD QmH QSw Qlh QdMX.

Import QsO QoV QaZ Qae Qcz Qav Qgk Qfp QdMf Qld QdMN QxA QxB QdNa QdNb.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdSM QdPE QdLN Qa4y.
 

Import Qdqi.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:YjF YJM hashes_price.
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr Yc3)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdqd.hashes_heap _ u M B U P At)as[Heap Cap].
pose proof(YkgQ _ _ _ _ _(hashes_ok _ _)u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in*;lia.
Qed.
End Qdqj.

Module Qdqk.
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

Import Qa47.

Import Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D Qa4E.
Local Open Scope fmap_scope.
Import Qa4F.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee(n:funname):nat:=
if bool_decide(n=strlit "bswap64")then 3%nat else
if bool_decide(n=strlit "st_le32")then 1%nat else
if bool_decide(n=strlit "st_be32")then 1%nat else
if bool_decide(n=strlit "u256_from_word")then 1%nat else
if bool_decide(n=strlit "u256_is_zero")then 3%nat else
if bool_decide(n=strlit "u256_bit")then 1%nat else
if bool_decide(n=strlit "u256_add_carry")then 2%nat else
if bool_decide(n=strlit "u256_add")then 3%nat else
if bool_decide(n=strlit "u256_sub")then 9%nat else
if bool_decide(n=strlit "mul64x64")then 5%nat else
if bool_decide(n=strlit "u256_mul")then 6%nat else
if bool_decide(n=strlit "u256_mul_full")then 20%nat else
if bool_decide(n=strlit "u256_divmod")then 1%nat else
if bool_decide(n=strlit "u256_div")then 1%nat else
if bool_decide(n=strlit "u256_to_be32")then 1%nat else
if bool_decide(n=strlit "sha256_block")then 326%nat else
if bool_decide(n=strlit "sha256_pair")then 535%nat else
if bool_decide(n=strlit "keccak_f1600")then 1210%nat else
if bool_decide(n=strlit "htab_item")then 3%nat else
if bool_decide(n=strlit "fp_mul")then 98%nat else
if bool_decide(n=strlit "fp_sqr")then 65%nat else
if bool_decide(n=strlit "mod_half")then 2%nat else
if bool_decide(n=strlit "fn_mul")then 2%nat else
if bool_decide(n=strlit "ec_double")then 4%nat else
if bool_decide(n=strlit "ec_add_affine")then 5%nat else
if bool_decide(n=strlit "lst_push")then 1%nat else
if bool_decide(n=strlit "stack_pop")then 1%nat else
if bool_decide(n=strlit "rmd_f")then 6%nat else
if bool_decide(n=strlit "blake2_g")then 5%nat else
if bool_decide(n=strlit "p256_fp_mul")then 95%nat else
if bool_decide(n=strlit "p256_fp_sqr")then 51%nat else
if bool_decide(n=strlit "p256_ec_double")then 4%nat else
if bool_decide(n=strlit "p256_ec_add_affine")then 5%nat else
if bool_decide(n=strlit "fq_mul")then 175%nat else
if bool_decide(n=strlit "bls_fp_add_raw")then 3%nat else
if bool_decide(n=strlit "bls_fp_sub_raw")then 4%nat else
if bool_decide(n=strlit "bls_fp_add")then 2%nat else
if bool_decide(n=strlit "bls_fp_sub")then 4%nat else
if bool_decide(n=strlit "bls_fp_mul")then 108%nat else
if bool_decide(n=strlit "bls_fp_shr1")then 2%nat else
if bool_decide(n=strlit "bls_fp_half_can")then 4%nat else
if bool_decide(n=strlit "bls_fp_from_be48")then 8%nat else
if bool_decide(n=strlit "fp2_set_one")then 5%nat else
if bool_decide(n=strlit "fp2_add")then 6%nat else
if bool_decide(n=strlit "fp2_mul")then 5%nat else
if bool_decide(n=strlit "fp2_mul_xi")then 3%nat else
if bool_decide(n=strlit "fp2_scale")then 5%nat else
if bool_decide(n=strlit "fp6_sub")then 1%nat else
if bool_decide(n=strlit "g1_add")then 3%nat else
if bool_decide(n=strlit "withdrawal_rlp_len")then 7%nat else
O.
Fixpoint cticks(k:nat)(p:crepLang.prog a) :=
match k with O=>p|Datatypes.S j=>crepLang.Seq crepLang.Tick(cticks j p)end.
Definition billed(m:fmap funname(list N*crepLang.prog a)):=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,cticks(entry_fee name)p))m.
Definition charge(s:crepSem.state a F):=crepSem.set_code(billed(crepSem.code s))s.
Definition code_rel ctxt m:=crep_to_loopProof.code_rel ctxt(billed m).
Definition rels(s:crepSem.state a F) (t:loopSem.state a F)ctxt l:=
state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l:rels s t ctxt l ->crepSem.clock s=clock t.
Proof. intros(S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->
FLOOKUP(billed m)f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval(charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p:crepLang.prog a) (s:crepSem.state a F)budget:=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->
exists ck u,ck<=budget/\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(nc_res res,u) /\
state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.


Definition atomic {a}(p:crepLang.prog a):Prop:=match p with
|crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False
|_=>True end.
Lemma atom_code {a F} p(s:crepSem.state a F)r u:atomic p ->
crepSem.evaluate(p,s)=(r,u) ->crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn[atomic];intros A E;try contradiction;
rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;
rewrite ?eval_charge;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn[charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as<- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation(p:crepLang.prog a)b:crep_block_ticks p=Some b ->
atomic p ->forall s:crepSem.state a F,simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct(Qa49.source_block_simulation p b P(charge s)r(charge u)t ctx l
(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval:forall(s:crepSem.state a F) (e:crepLang.exp a)v t ctxt tmp l p le ntmp nl,
crepSem.eval s e=SOME v/\
state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals t) /\
code_rel ctxt(crepSem.code s) (code t) /\
locals_rel ctxt l(crepSem.locals s) (locals t) /\
compile_exp ctxt tmp l e= (p, (le, (ntmp,nl))) /\
vmax ctxt<tmp ->
exists ck st,evaluate(nested_seq p,set_clock(clock t+ck)t) = (NONE,st) /\
eval st le=SOME(wlab_wloc v) /\
state_rel s st/\ mem_rel(crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
globals_rel(crepSem.globals s) (globals st) /\
code_rel ctxt(crepSem.code s) (code st) /\
locals_rel ctxt nl(crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval(charge s)e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End Qdqk.

Module Qdql.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill(i:N) :nat:=
if i=? 84 then 3%nat else
if i=? 86 then 1%nat else
if i=? 88 then 1%nat else
if i=? 99 then 1%nat else
if i=? 102 then 3%nat else
if i=? 104 then 1%nat else
if i=? 115 then 2%nat else
if i=? 116 then 3%nat else
if i=? 117 then 9%nat else
if i=? 119 then 5%nat else
if i=? 120 then 6%nat else
if i=? 121 then 20%nat else
if i=? 129 then 1%nat else
if i=? 130 then 1%nat else
if i=? 147 then 1%nat else
if i=? 151 then 326%nat else
if i=? 154 then 535%nat else
if i=? 156 then 1210%nat else
if i=? 197 then 3%nat else
if i=? 206 then 98%nat else
if i=? 207 then 65%nat else
if i=? 211 then 2%nat else
if i=? 215 then 2%nat else
if i=? 223 then 4%nat else
if i=? 224 then 5%nat else
if i=? 437 then 1%nat else
if i=? 475 then 1%nat else
if i=? 627 then 6%nat else
if i=? 633 then 5%nat else
if i=? 645 then 95%nat else
if i=? 646 then 51%nat else
if i=? 650 then 4%nat else
if i=? 651 then 5%nat else
if i=? 661 then 175%nat else
if i=? 708 then 3%nat else
if i=? 709 then 4%nat else
if i=? 710 then 2%nat else
if i=? 711 then 4%nat else
if i=? 714 then 108%nat else
if i=? 718 then 2%nat else
if i=? 719 then 4%nat else
if i=? 725 then 8%nat else
if i=? 731 then 5%nat else
if i=? 734 then 6%nat else
if i=? 739 then 5%nat else
if i=? 741 then 3%nat else
if i=? 742 then 5%nat else
if i=? 750 then 1%nat else
if i=? 771 then 3%nat else
if i=? 844 then 7%nat else
O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p|S k=>Seq Tick(ticks k p)end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in(i,match p with Seq h b=>Seq h(ticks(bill i)b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted(p:list(N*prog 64)):=filter_skip(List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i(h p:prog 64) :
emitted[(i,Seq h(Seq Tick p))] =emitted[(i,Seq h p)].
Proof.
unfold emitted;cbn[List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct(flatten false h i _[] [])as[x[b m]].
destruct(flatten false p i m[] [])as[y[d k]].
cbn[filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i(h p:prog 64)n:
emitted[(i,Seq h(ticks n p))] =emitted[(i,Seq h p)].
Proof. induction n;[reflexivity|cbn[ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list(ds:list(N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as[|[i p]ds IH];[reflexivity|].
assert(Head:emitted[meter(i,p)]=emitted[(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in*;cbn[List.map filter_skip]in*.
destruct(prog_to_section(meter(i,p))), (prog_to_section(i,p)).
cbn[filter_skip]in*. rewrite IH. now inversion Head.
Qed.
Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End Qdql.

Module Qdqm.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
 
Section Segments.
Context {a:N}.
 
 
Definition esc:N:=3.
Definition C:N:=10.
Variable extra:option N->N.
Fixpoint fee(p:wordLang.prog a)(post:N):N:=
match p with
|wordLang.Seq l r=>fee l(fee r post)
|wordLang.If _ _ _ l r=>N.max(fee l post)(fee r post)
|wordLang.Loop _ b _=>N.max C post+1
|wordLang.Call None d _ _=>C+extra d-1
|wordLang.Call(Some(_,(_, (q,_))))d _ h=>extra d-1+N.max C(N.max(fee q post)(match h with None=>C|Some(_, (t,_))=>esc+fee t post end))
|wordLang.Tick=>post-1
|wordLang.Raise _=>C+1-esc
|wordLang.ShareInst _ _ _=>post+1
|wordLang.Break _|wordLang.Continue _|wordLang.Return _ _=>C
|_=>post end.
Fixpoint loops(p:wordLang.prog a):N:=
match p with
|wordLang.Seq l r|wordLang.If _ _ _ l r=>N.max(loops l)(loops r)
|wordLang.Loop _ b _=>N.max(fee b C) (loops b)
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>N.max(loops q)(match h with None=>0|Some(_, (t,_))=>loops t end)
|_=>0 end.
Fixpoint supported(p:wordLang.prog a) :bool:=
match p with
|wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l&&supported r
|wordLang.Loop _ b _=>supported b
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q&&match h with None=>true|Some(_, (t,_))=>supported t end
|wordLang.Call None _ _ None=>true
|_=>match Yal8 p with Some _=>true|None=>false end end.
End Segments.
Definition premium(d:option N):N:=match d with
|None=>4|Some i=>if i=?304 then 4 else if(i=?165)||(i=?319)then 2 else
if(i=?300)||(i=?301)||(i=?303)||(i=?333)||(i=?599)then 3 else 1 end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t)in supported p&& (fee premium p C<=? C+premium(Some(fst t))) && (loops premium p<=? C+1).

Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
End Qdqm.

Module Qdqn.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition due(post:N) (r:option(wordSem.result a)):=match r with
|None=>post|Some(wordSem.Exception _ _)=>7
|Some(wordSem.Result _ _)|Some(wordSem.Break _)|Some(wordSem.Continue _)=>10
|_=>0 end.
Definition paid ac p s post:Prop:=
exists k,Yt0 k ac(p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) ->
k+due post r+wordSem.clock u<=fee premium p post+wordSem.clock s.
Lemma seq_paid ac p q s post:
paid ac p s(fee premium q post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u post) ->
paid ac(wordLang.Seq p q)s post.
Proof.
intros(k&B&L)H.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- exists(YalB p s k(fun _=>0));split.
+apply sequence_simulation;[exact B|intros ? X;congruence].
+specialize(L _ _ eq_refl);unfold YalB;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as<- <-.
cbn[fee];destruct z;cbn[due]in*;lia.
- destruct(H _ eq_refl)as(j&D&J).
exists(YalB p s k(fun _=>j));split.
+apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as<-;exact D].
+specialize(L _ _ eq_refl);unfold YalB;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn[fee due]in*;lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s post ->paid ac q s post ->paid ac(wordLang.If cmp reg ri p q)s post.
Proof.
intros(k&B&L)(j&D&J).
exists(YalC cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold YalC;rewrite wordSem.evaluate_eqn in R;cbn[wordSem.evaluate_body]in R;cbn[fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as<- _;cbn[due];lia].
- specialize(L _ _ R);lia.
- specialize(J _ _ R);lia.
Qed.
End Credit.
End Qdqn.

Module Qdqo.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm Qdqn.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma call_path_credit post ret dest args h s p x r u z v:
call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match YHB ret h r u with
|None=>v=u/\ due post z<=due C r
|Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct(wordSem.get_vars args s)as[xs|]; [|discriminate C0].
destruct(wordSem.bad_dest_args dest args); [injection parent as<- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[q ss]]|]; [|discriminate C0].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_||_)%bool; [injection parent as<- _;contradiction|].
destruct(wordSem.cut_envs live(wordSem.locals s))as[envs|]; [|discriminate C0].
injection C0 as<- <-. rewrite(proj2(N.eqb_neq _ _)nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as[[loc vals|loc val| | | | | |]|];cbn[YHB];try(injection parent as<- <-;first[contradiction|split;reflexivity]).
+destruct(_||_)%bool; [injection parent as<- _;contradiction|].
destruct(wordSem.pop_env u)as[y|]; [|injection parent as<- _;contradiction].
destruct(bool_decide _); [exact parent|injection parent as<- _;contradiction].
+destruct h as[[hv[handler[lab1 lab2]]]|]; [|injection parent as<- <-;split;reflexivity].
destruct(negb _); [injection parent as<- _;contradiction|].
destruct(bool_decide _); [exact parent|injection parent as<- _;contradiction].
- injection C0 as<- <-. destruct(bool_decide _); [|injection parent as<- _;contradiction].
rewrite(proj2(N.eqb_neq _ _)nz),body in parent.
destruct r as[[| | | | | | |]|];injection parent as<- <-;try contradiction;split;reflexivity.
Qed.

Lemma miss ret dest args h s z v post:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/call_child ret dest args h s=None) ->due post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct(wordSem.get_vars args s);[|injection R as<- _;reflexivity].
destruct(wordSem.bad_dest_args dest args);[injection R as<- _;reflexivity|].
destruct(wordSem.find_code _ _ _)as[[ys[q ss]]|];[|injection R as<- _;reflexivity].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_||_)%bool;[injection R as<- _;reflexivity|].
destruct(wordSem.cut_envs live(wordSem.locals s));[|injection R as<- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as<- _;reflexivity|discriminate].
- destruct(bool_decide _);[|injection R as<- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as<- _;reflexivity|discriminate].
Qed.
End Credit.
End Qdqo.

Module Qdqp.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm Qdqn Qdqo.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma cont_fee post ret dest args h r u q y:
YHB ret h r u=Some(q,y) ->
premium dest+fee premium q post+C<=fee premium(wordLang.Call ret dest args h)post+1+due C r.
Proof.
unfold YHB. destruct ret as[[vs[live[k labels]]]|],r as[[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros[= <- _];cbn[fee due];unfold C;lia.
- destruct h as[[v[p lab]]|];[|discriminate];intros[= <- _];cbn[fee due];unfold C,esc;lia.
Qed.
Lemma paid_call ac ret dest args h s post:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
paid ac p x C/\ fee premium p C<=C+premium dest) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->YHB ret h r u=Some(q,y) ->paid ac q y post) ->
paid ac(wordLang.Call ret dest args h)s post.
Proof.
intros Body Next.
assert(Off:(wordSem.clock s=0 \/call_child ret dest args h s=None) ->
paid ac(wordLang.Call ret dest args h)s post).
{ intro A;exists(0+0);split.
- apply YalJ;destruct A;intros;congruence.
- intros z v D;rewrite(miss _ _ _ _ _ _ _ _ D A);pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));lia. }
destruct(N.eq_dec(wordSem.clock s)0)as[Z|NZ];[apply Off;auto|].
destruct(call_child ret dest args h s)as[[p x]|]eqn:X;[|apply Off;auto].
destruct(Body _ _ eq_refl NZ)as((k&K&L) &Fee).
pose proof(proj1(proj2(YalG _ _ _ _ _ _ _ X)))as T.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U;specialize(L _ _ eq_refl).
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[Bad|Ok].
{ exists 0;split.
- intros ? ? ? ? ? ? ? ? ? ? ? ? [run[good _]];congruence.
- intros ? ? E;rewrite D in E;injection E as<- <-;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));subst z;cbn[due];lia. }
pose proof(call_path_credit post _ _ _ _ _ _ _ _ _ _ _ X NZ U D Ok)as Path.
destruct(YHB ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ eq_refl NZ U Y)as(j&J&B).
exists(k+j);split.
+apply YalJ.
*intros a1 a2 A _;rewrite X in A;injection A as<- <-;exact K.
*intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as<- <-;rewrite U in E;injection E as<- <-;rewrite Y in F0;injection F0 as<- <-;exact J.
+intros ? ? E;rewrite D in E;injection E as<- <-.
specialize(B _ _ Path);pose proof(proj2(YalH _ _ _ _ _ _ Y)).
pose proof(cont_fee post ret dest args h r u q y Y);lia.
- exists(k+0);split.
+apply YalJ.
*intros a1 a2 A _;rewrite X in A;injection A as<- <-;exact K.
*intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as<- <-;rewrite U in E;injection E as<- <-;congruence.
+intros ? ? E;rewrite D in E;injection E as<- <-;destruct Path as[->Le].
destruct ret as[[vs[live[pr labels]]]|];cbn[fee];lia.
Qed.
End Credit.
End Qdqp.

Module Qdqq.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm Qdqn.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma basic_paid ac p b s post:Yal8 p=Some b ->paid ac p s post.
Proof.
intros P;destruct p;try discriminate P;
first[exists 0;split;[apply YhtX|]
|exists b;split;[apply YalA;exact P|]];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as<-;cbn[fee];unfold C,esc;wev E.
all:repeat match type of E with
|context[if ?d then _ else _]=>destruct d eqn:?
|context[match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as<- _;cbn[due];lia].
all:try solve[injection E as<- <-;cbn[due];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as<- <-;cbn[due];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
|context[if ?d then _ else _]=>destruct d eqn:?
|context[match ?v with _=>_ end]=>destruct v eqn:?
|context[wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
|context[wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
|context[wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
|context[wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as<- _;cbn[due];lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due];lia.
Qed.
End Credit.
End Qdqq.

Module Qdqr.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm Qdqn.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Lemma loop_paid ac names p en s post:
fee premium p C<=11 ->
(forall x,wordSem.cut_state(names,LN)s=Some x ->paid ac p x C) ->
(forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac(wordLang.Loop names p en) (wordSem.dec_clock u)post) ->
paid ac(wordLang.Loop names p en)s post.
Proof.
intros P B H.
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X.
2:{ exists(YalD names p s(fun _=>0)(fun _=>0));split.
- apply loop_step;intros;congruence.
- unfold YalD;rewrite X;intros r t R;rewrite wev_loop,X in R;injection R as<- <-;cbn[due fee];ws_fields;lia. }
destruct(B x eq_refl)as(k&K&L).
pose proof(proj1(wcut_state_fields _ _ _ X))as Clock.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U.
specialize(L _ _ eq_refl).
assert(A:exists j,(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
Yt0 j ac(wordLang.Loop names p en,wordSem.dec_clock u) /\
forall z v,wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u)=(z,v) ->
j+due post z+wordSem.clock v<=fee premium(wordLang.Loop names p en)post+wordSem.clock(wordSem.dec_clock u))).
{ destruct(wordSem.cont_loop r)eqn:R;[|exists 0;congruence].
destruct(N.eq_dec(wordSem.clock u)0)as[Z|NZ];[exists 0;intros;contradiction|].
destruct(H x r u eq_refl U R NZ)as(j&J);exists j;intros;exact J. }
destruct A as(j&J).
exists(YalD names p s(fun _=>k)(fun _=>j));split.
- apply loop_step.
+intros y Y;rewrite X in Y;injection Y as<-;exact K.
+intros y q v Y V R Z;rewrite X in Y;injection Y as<-;rewrite U in V;injection V as<- <-;exact(proj1(J R Z)).
- unfold YalD;rewrite X,U;intros z v V;rewrite wev_loop,X,U in V.
cbn[fee];unfold C in*.
destruct(wordSem.cont_loop r)eqn:R.
+assert(Q:due 10 r=10)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
destruct(wordSem.clock u=?0)eqn:Z.
*injection V as<- <-;cbn[due];unfold wordSem.flush_state;ws_fields;lia.
*apply N.eqb_neq in Z;pose proof(proj2(J eq_refl Z)_ _ V)as M;cbn[fee]in M;unfold C,wordSem.dec_clock in M;ws_fields;lia.
+destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
*apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W.
-- pose proof(proj1(wcut_state_fields _ _ _ W));injection V as<- <-;cbn[due]in*;lia.
-- injection V as<- <-;cbn[due]in*;ws_fields;lia.
*destruct r as[[| | | | | | |]|];try discriminate;injection V as<- <-;cbn[due]in*;lia.
Qed.
End Credit.
End Qdqr.

Module Qdqs.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm Qdqn Qdqp Qdqq Qdqr.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition valid(code:num_map(N*wordLang.prog a)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true/\ fee premium q C<=C+premium(Some i) /\ loops premium q<=11.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported Yal8]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];try discriminate.
all:try apply Bool.andb_true_iff in B as[L R];repeat split;try discriminate;first[apply IH;assumption|exact Logic.I].
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply IH;exact B.
Qed.
Lemma stable p s r u:valid(wordSem.code s) ->supported p=true ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros tab P Run;symmetry;eapply no_install_evaluate_const_code;split;[exact Run|].
split;[apply support_no_install;exact P|].
intros i n q L;apply support_no_install;exact(proj1(tab i n q L)).
Qed.
Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Lemma child_credit ret dest args h s p x:
call_child ret dest args h s=Some(p,x) ->
exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ premium(Some idx)<=premium dest.
Proof.
intros C. destruct(YalG _ _ _ _ _ _ _ C)as(_&_&i&n&L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _=? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as<- _. exists d,m;split; [exact E|lia].
+injection C as<- _. exists d,m;split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. repeat match goal with|-context[if ?test then _ else _]=>destruct test end;lia.
Qed.


Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->loops premium(wordLang.Call ret dest args h)<=11 ->
YHB ret h r u=Some(q,y) ->supported q=true/\ loops premium q<=11.
Proof.
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler lab]]|],r as[[| | | | | | |]|];
cbn[YHB supported loops];try solve[intros;discriminate].
all:repeat match goal with|-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u)end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];injection E as<- _;split;first[assumption|lia].
Qed.
End Credit.
End Qdqs.

Module Qdqt.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdqm Qdqn Qdqp Qdqq Qdqr Qdqs.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Theorem word_credit ac cap:forall p s post,
wordSem.clock s<=cap ->valid(wordSem.code s) ->supported p=true ->loops premium p<=11 ->paid ac p s post.
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st post Lim Tab Supp Loop;
try solve[eapply basic_paid;reflexivity|discriminate Supp].
- apply paid_call.
+intros q x Call NZ;destruct(YalG _ _ _ _ _ _ _ Call)as(E&T&_).
destruct(child_credit _ _ _ _ _ _ _ Call)as(i&n&Look&Le).
destruct(Tab _ _ _ Look)as(Q&Price&Cy).
split;[apply(lower(wordSem.clock x));try lia;try assumption;now rewrite E|lia].
+intros b x r u q y Call NZ Run Follow.
destruct(YalG _ _ _ _ _ _ _ Call)as(E&T&i&n&Look).
destruct(continuation _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(YalH _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(lower(wordSem.clock y));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U(proj1(Tab _ _ _ Look))Run).
- cbn[supported loops]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B].
apply seq_paid;[apply IHp1;try assumption;lia|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;try assumption;try lia;now rewrite(stable _ _ _ _ Tab A E).
- cbn[supported loops]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B].
apply if_paid;[apply IHp1|apply IHp2];try assumption;lia.
- cbn[supported loops]in Supp,Loop;apply loop_paid;[lia| |].
+intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(lower(wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(valid(wordSem.code u));now rewrite(stable _ _ _ _ T Supp E).
Qed.
End Credit.

Theorem Ylmj:valid(fromAList WordPipeline.optimized).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff,!N.leb_le in H;unfold C in*;change(10+1)with 11 in H;tauto.
Qed.
End Qdqt.

Module Qdqu.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import Qdqt Qdqs Qdqm Qdqn.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry:forall ac start(s:wordSem.state a(N*c)ffi_t)k res s1(t:stackSem.state a c ffi_t)lens,
valid(wordSem.code s) ->premium(Some start)=1 ->
wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\
res<>SOME wordSem.Error/\ state_rel ac k 0 0 s t lens 0 ->
exists ck(t1:stackSem.state a c ffi_t)res1,
ck<=wordSem.clock s+10/\
evaluate(Call NONE(inl start)NONE,set_clock(clock t+ck)t) = (res1,t1) /\
(n2w 1:word a) <>n2w 0/\ (n2w 2:word a) <>n2w 0/\
if ⌜OPTION_MAP compile_result res=res1⌝ then
wordSem.ffi s1=ffi t1/\ wordSem.clock s1=clock t1
else
res1=SOME(Halt(Word(n2w 2))) /\
isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\
the(wordSem.stack_limit s1+1) (wordSem.stack_max s1) >wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero(Hev&Hres&H).
pose proof H as HS. sr_destr HS.
destruct(word_credit ac(wordSem.clock s) (wordLang.Call None(Some start) [0]None)s 10(N.le_refl _)price eq_refl(N.le_0_l _))as(b&B&L).
specialize(L _ _ Hev). cbn[fee]in L. rewrite zero in L. unfold C in L.
assert(Bound:b<=wordSem.clock s+10)by lia.
destruct(B k 0 0 res s1 t Nil(LENGTH(bitmaps t))Nil
(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck&t1&res1&bound&Ev&HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck,t1,res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res=res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];
first[exact HR
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR))
|destruct HR as(l0&l&HR0&_);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qdqu.

Module Qdqv.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import Qdql.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped(x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb(bill(fst x))O end.
Lemma map_meter(f:N*prog a ->N*prog a)ds:
(forall x,shaped x=true ->meter(f x)=f(meter x)) ->
forallb shaped ds=true ->map meter(map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as[|x ds IH];[reflexivity|].
cbn[map forallb];rewrite Bool.andb_true_iff;intros(X&Y);now rewrite C,IH.
Qed.
Lemma on_body(f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks(bill i)p))) ->
forall x,shaped x=true ->meter(f x)=f(meter x).
Proof.
intros I C[i p]H.
destruct(bill i)eqn:B.
- pose proof(I i p)as E. destruct(f(i,p))as[j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f(p:prog a)n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter(stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter(stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k(p:prog a)n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter(map(stack_remove.prog_comp j off k)ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next(p:prog a)n k:stack_alloc.next_lab(ticks n p)k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k(p:prog a)n:
stack_alloc.comp i k(ticks n p)=let '(q,l):=stack_alloc.comp i k p in(ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter(map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End Qdqv.

Module Qdqw.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.

Import stack_rawcallProof.

Definition receives(d:N):bool:=List.existsb(N.eqb d) [128;256;306;308;146;661;714;786].
Section Growth.
Context {a:N} (sizes:spt N).
Definition Ylmk(bonus:bool) (x y:prog a):bool:=
match dest_case x y with
|None=>true
|Some(k,d)=>match lookup d sizes with
|None=>false
|Some l=>(l<=?k)||(bonus&&receives d)
end end.
Fixpoint legal(bonus:bool) (p:prog a):bool:=
match p with
|Seq x y=>Ylmk bonus x y&& (legal bonus x&&legal bonus y)
|If _ _ _ l r=>legal bonus l&&legal bonus r
|Loop b=>legal bonus b
|Call(Some(q,_))_ h=>legal bonus q&&match h with Some(t,_)=>legal bonus t|None=>true end
|Install _ _ _ _ _=>false
|_=>true end.
Definition Ylml(d:N)(p:prog a):bool:=
(match p with Seq(StackAlloc n)_=>match lookup d sizes with Some k=>n=?k|None=>false end|_=>true end)
&&legal true p&& (if receives d then legal false p else true).
Context {c F:Type}.
Definition valid(s:state a c F):Prop:=
(forall d p,lookup d(code s)=Some p ->Ylml d p=true) /\
(forall i,fst(snd(compile_oracle s i))=[]).
Lemma Ylmm p(s:state a c F)r t:evaluate(p,s)=(r,t) ->valid s ->valid t.
Proof.
intros E(V&O);destruct(evaluate_code_bitmaps p s r t E)as(k&Eo&Ec&_).
split.
- intros n q L;rewrite Ec in L;apply stack_allocProof.lookup_FOLDL_union_IMP in L as[L|(tab&M&L)]; [exact(V n q L)|].
apply in_map_iff in M as(x& <- &Hx);apply In_GENLIST_iff in Hx as(i&Hi& ->).
rewrite sptree.lookup_fromAList in L;apply ALOOKUP_In in L.
change(List.In(n,q) (fst(snd(compile_oracle s i))))in L;rewrite O in L;contradiction.
- intros i;rewrite Eo;apply O.
Qed.
Lemma Ylmn(s:state a c F)d p:valid s ->lookup d(code s)=Some p ->legal true p=true.
Proof. intros(V&_)E;specialize(V _ _ E);unfold Ylml in V;rewrite !Bool.andb_true_iff in V;tauto. Qed.
Lemma known_call(s:state a c F)d p:valid s ->find_code d(regs s)(code s)=Some p ->legal true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(Ylmn s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(Ylmn s _ _ V)|discriminate].
Qed.
End Growth.
End Qdqw.

Module Qdqx.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.

Import stack_rawcallProof.

Import Qdql Qdqv Qdqw.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb(fun t=>Ylml idx(fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a))t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t(p:prog a)n:comp t(ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter(stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body(fun '(n,b)=>(n,comp_top(collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite<-RawCalls.rawCalls_eq;symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End Qdqx.

Module Qdqy.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill(i:N) :nat:=
if i=? 151 then 25%nat else if i=? 154 then 43%nat else if i=? 661 then 8%nat else O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p|S k=>Seq Tick(ticks k p)end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in(i,match p with Seq h b=>Seq h(ticks(bill i)b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted(p:list(N*prog 64)):=filter_skip(List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i(h p:prog 64) :
emitted[(i,Seq h(Seq Tick p))] =emitted[(i,Seq h p)].
Proof.
unfold emitted;cbn[List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct(flatten false h i _[] [])as[x[b m]].
destruct(flatten false p i m[] [])as[y[d k]].
cbn[filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i(h p:prog 64)n:
emitted[(i,Seq h(ticks n p))] =emitted[(i,Seq h p)].
Proof. induction n;[reflexivity|cbn[ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list(ds:list(N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as[|[i p]ds IH];[reflexivity|].
assert(Head:emitted[meter(i,p)]=emitted[(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in*;cbn[List.map filter_skip]in*.
destruct(prog_to_section(meter(i,p))), (prog_to_section(i,p)).
cbn[filter_skip]in*. rewrite IH. now inversion Head.
Qed.
Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End Qdqy.

Module Qdqz.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import Qdqy.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped(x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb(bill(fst x))O end.
Lemma map_meter(f:N*prog a ->N*prog a)ds:
(forall x,shaped x=true ->meter(f x)=f(meter x)) ->
forallb shaped ds=true ->map meter(map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as[|x ds IH];[reflexivity|].
cbn[map forallb];rewrite Bool.andb_true_iff;intros(X&Y);now rewrite C,IH.
Qed.
Lemma on_body(f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks(bill i)p))) ->
forall x,shaped x=true ->meter(f x)=f(meter x).
Proof.
intros I C[i p]H.
destruct(bill i)eqn:B.
- pose proof(I i p)as E. destruct(f(i,p))as[j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f(p:prog a)n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter(stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter(stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k(p:prog a)n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter(map(stack_remove.prog_comp j off k)ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next(p:prog a)n k:stack_alloc.next_lab(ticks n p)k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k(p:prog a)n:
stack_alloc.comp i k(ticks n p)=let '(q,l):=stack_alloc.comp i k p in(ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter(map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End Qdqz.

Module Qdr0.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.

Import stack_rawcallProof.

Import Qdqy Qdqz Qdqw.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb(fun t=>Ylml idx(fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a))t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t(p:prog a)n:comp t(ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter(stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body(fun '(n,b)=>(n,comp_top(collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite<-RawCalls.rawCalls_eq;symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End Qdr0.

Module Qdr1.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import Qa3s Qa3w Qa3x.


Import Qa3y Qdqy Qdqz Qdr0 Qa3r.

Definition allocated:=List.map meter StackAllocation.allocated.
Definition measured_removed:=List.map meter StackRemoval.removed.
Lemma Ylmo:List.forallb shaped RawCalls.rawCalls=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylmp:List.forallb shaped StackAllocation.allocated=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ylmq:List.forallb shaped StackRemoval.removed=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile(backend.data_conf baselineBackendConfig)raw=allocated.
Proof.
unfold raw,allocated;rewrite<-StackAllocation.allocated_eq.
unfold stack_alloc.compile;rewrite List.map_app,alloc_meter by exact Ylmo;reflexivity.
Qed.
Lemma removed_eq:stack_remove.compile false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof.
unfold allocated,measured_removed;rewrite<-StackRemoval.removed_eq.
unfold stack_remove.compile;rewrite List.map_app,remove_meter by exact Ylmp;reflexivity.
Qed.
Lemma renamed_eq:stack_names.compile YOm measured_removed=metered.
Proof.
unfold measured_removed,metered;rewrite<-StackNames.renamed_eq,rename_meter by exact Ylmq;reflexivity.
Qed.
Lemma reachable_metered:YajQ 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F)oracle rename_oracle bm space fuel r u:
let removed:=stack_namesProof.make_init YOm(fromAList measured_removed)rename_oracle s in
let before:=make_init_any YHc YCy bm space oracle false(asm.addr_offset ac)YyH(fromAList allocated)removed in
discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location oracle allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList metered ->
compile_oracle s=(I ## (stack_names.compile YOm ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None(inl bvl_to_bvi.InitGlobals_location)None,set_clock fuel before)=(r,u) ->r<>Some Error ->
exists v,evaluate(Call None(inl 0)None,set_clock(fuel+1)s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct(Yajs 6 YHc YCy bm space YyH bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac)allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate)empty run ok)
as(v&exec&trace).
rewrite<-renamed_eq in code_ok.
destruct(Yajv YOm measured_removed rename_oracle s 0(fuel+1)r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec)as(w&named&events).
exists w;split; [exact named|now rewrite events].
Qed.
End Qdr1.

Module Qdr2.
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

Import Qa47.

Import Qa48 Qa4F Qa4J QfG QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4M Qa4K.



Import FrontendWords.
Import Qa4N Qa4O.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4P Qa4Z.



Import Qa4a Qa4b.

Import stackSem.
Import Qa4c Qa4e Qa4d ExactAllocation.

Import Qa4f Qa3y Qa4g AllocationInit Qa4h.



Import Qa4i Qa4s.



Import Qa4t.
 
Import QcIE Qdqt Qdqu.

Import Qdqy Qdr0 Qdr1 Qdqm Qdqs.
Import sptree.
Fixpoint wticks(n:nat)(p:wordLang.prog 64) :=
match n with Datatypes.O=>p|Datatypes.S m=>wordLang.Seq wordLang.Tick(wticks m p)end.
Definition wmeter(x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in(i,(k,wticks(bill i)p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.


Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f))Qdr0.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s:stackSem.state 64 c F) :
stackSem.code s=fromAList Qdr0.raw ->
(forall i,fst(snd(stackSem.compile_oracle s i))=[]) ->YalM s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with(x:=(idx,p))in approved; [exact approved|exact L].
- intros i k p H;rewrite oracle in H;discriminate.
Qed.

Definition guest_raw_input {c F} co(s:stackSem.state 64 c F) :=
stack_allocProof.make_init YS5(fromAList ds)co s.
End Qdr2.

Module Qdr3.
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

Import Qa47.

Import Qa48 Qa4F Qa4J QfG QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4M Qa4K.



Import FrontendWords.
Import Qa4N Qa4O.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4P Qa4Z.



Import Qa4a Qa4b.

Import stackSem.
Import Qa4c Qa4e Qa4d ExactAllocation.

Import Qa4f Qa3y Qa4g AllocationInit Qa4h.



Import Qa4i Qa4s.



Import Qa4t.
 
Import QcIE Qdqt Qdqu.

Import Qdql Qdqx Qdqm Qdqs.
Import sptree.

Definition wticks:=Qdr2.wticks.
Definition wmeter(x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in(i,(k,wticks(bill i)p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.
End Qdr3.

Module Qdr4.
Import Base.
Import list.

Import Qdql Qdr3.

Open Scope N_scope.
Fixpoint lticks(k:nat)(p:loopLang.prog 64):=match k with
|O=>p|S j=>loopLang.Seq loopLang.Tick(lticks j p)end.
Definition lmeter(x:N*(list N*loopLang.prog 64)) :=
let '(i,(k,p)):=x in(i,(k,lticks(bill i)p)).
Definition Ylmr:=List.map lmeter FrontendLoops.loops.
Definition Ylms:=List.map wmeter FrontendWords.words.
Lemma vars k p l:loopLang.acc_vars(lticks k p)l=loopLang.acc_vars p l.
Proof. induction k;auto. Qed.
Lemma comp_ticks k i args p:loop_to_word.comp_func i args(lticks k p)=
Qdr2.wticks k(loop_to_word.comp_func i args p).
Proof.
unfold loop_to_word.comp_func;rewrite vars.
induction k;[reflexivity|].
cbn[lticks Qdr2.wticks loop_to_word.comp]. rewrite<-IHk.
destruct(loop_to_word.comp _ _ _);reflexivity.
Qed.
Lemma Ylmt:loop_to_word.compile Ylmr=Ylms.
Proof.
unfold Ylmr,Ylms;rewrite<-FrontendWords.words_eq.
generalize FrontendLoops.loops. induction l as[|[i[args p]]l IH];[reflexivity|].
unfold loop_to_word.compile,loop_to_word.compile_prog in*.
cbn[List.map lmeter wmeter MAP];rewrite comp_ticks,IH;reflexivity.
Qed.
End Qdr4.

Module Qdr5.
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

Import Qa47.

Import Qa48 Qa4F Qa4J QfG QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdqk Qdr4.


Definition Ylmu:=List.map(fun '(f,(ns,p))=>(f,(ns,cticks(entry_fee f)p)))FrontendCrep.crep.
Definition Ylmv:=crep_to_loop.compile_prog(ISA riscv_config)Ylmu.
Lemma Ylmw:loop_to_word.compile Ylmv=Ylms.
Proof. vm_compute;reflexivity. Qed.
End Qdr5.

Module Qdr6.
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

Import Qa47.

Import Qa48 Qa4F Qa4J QfG QG Qaj.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4K Qdqk Qdr4.


Import Qdr5.
Lemma Ylmx:code_rel2 Yako(alist_to_fmap Ylmu) (fromAList Ylmv).
Proof.
assert(F:make_funcs FrontendCrep.crep=make_funcs Ylmu).
{ unfold make_funcs,Ylmu;generalize FrontendCrep.crep;intro l.
rewrite !LENGTH_length,length_map.
set(ch:=fun x:funname*(list N*crepLang.prog 64)=>let '(f,(ns,p)):=x in(f,(ns,cticks(entry_fee f)p))).
assert(N:MAP FST(List.map ch l)=MAP FST l)by(subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn[MAP List.map FST];f_equal;assumption]).
assert(L:MAP(fun x=>LENGTH(FST(SND x))) (List.map ch l)=MAP(fun x=>LENGTH(FST(SND x)))l)by(clear N;subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn[MAP List.map FST SND];f_equal;assumption]).
rewrite N,L;reflexivity. }
unfold Yako;rewrite F.
apply(mk_ctxt_code_imp_code_rel2 _ _(strlit "main") (match ALOOKUP Ylmu(strlit "main")with Some(_,p)=>p|_=>crepLang.Skip end)).
split;vm_compute;reflexivity.
Qed.
End Qdr6.

Module Qdr7.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import Qa3z Qa40 QcIg QcIn.
Section Entry.
Context {a:N} {B C Ffi:Type}.
Theorem weighted_aligned_entry(cost:work a->N) :forall(mc_conf:machine_config a B C) (code:list(sec a))
(coracle:N ->config*list(sec a)) (c c' :config) (asm_conf:asm_config a)bytes(ms:B)
cbspace(t:asm_state a)m dm sdm i(ffi:ffi_state Ffi),
mc_conf_ok mc_conf/\
(no_share_mem_inst code ->
compiler_oracle_ok coracle c'.(labels) (LENGTH bytes)asm_conf mc_conf.(ffi_names)) /\
good_code(asmProps.config mc_conf.(target)) (@LN(spt N))code/\
asm_conf=asmProps.config mc_conf.(target) /\
c.(labels) =LN/\ c.(pos) =0/\
lab_to_target.compile asm_conf c code=SOME(bytes,c') /\
c'.(lab_to_target.ffi_names) =SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm/\
MAP(fun rec=>w2n(get_pc mc_conf.(target)ms) +entry_pc rec)c'.(shmem_extra) =
DROP i(MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =
ZIP(GENLIST(fun index=>index+i) (LENGTH c'.(shmem_extra)),
MAP(fun rec=> (nbytes rec, (Addr(addr_reg rec) (n2w(addr_off rec)),
(reg rec, (n2w(exit_pc rec) +get_pc mc_conf.(target)ms)%w))))c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) =SOME i/\
cbspace+LENGTH bytes+ffi_offset* (i+3) <dimword a/\
(forall ffis,c.(lab_to_target.ffi_names) =SOME ffis ->
EVERY(fun x=> ⌜exists s,x=ExtCall s⌝)ffis) ->
forall extra,filter_skip extra=filter_skip code ->forall ticks out u,
let original:=make_init mc_conf ffi t m dm sdm ms extra(lab_to_target.compile asm_conf)
(get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace coracle in
labSem.evaluate(labSem.set_clock ticks(align_dm(align_sdm original)))=(Halt out,u) ->
exists layout labs,
remove_labels(init_clock c)asm_conf 0 LN(TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered:=make_init mc_conf ffi t m dm sdm ms(filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target)ms+n2w(LENGTH bytes))%w cbspace((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle)in
state_rel(mc_conf,(layout,(labs,get_pc mc_conf.(target)ms)))filtered t ms/\ oracle_tie mc_conf ms filtered/\
exists v,labSem.evaluate(labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u/\
YHQ cost(labSem.set_clock ticks filtered)<=YHQ cost(labSem.set_clock ticks(align_dm(align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre extra Erased ticks out u orig run.
destruct(Yajw mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)
as(layout&labs&check&machine&tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof(proj1(proj1 pre))as dim. pose proof run as whole.
change(labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u))in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct(labSem.evaluate(labSem.set_clock ticks orig))as[r v]eqn:E.
injection run as -> <-.
change(labSem.ffi(align_dm(align_sdm v)))with(labSem.ffi v).
match goal with|- exists w,labSem.evaluate(labSem.set_clock ticks ?f)=_/\ _=>
assert(Rel:lab_filterProof.state_rel f orig)end.
{ split;[exists(compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro;try reflexivity. all:cbn[orig make_init labSem.pc];rewrite ?lab_filterProof.adjust_pc_0, ?Erased;try reflexivity;rewrite<-Erased;reflexivity. }
destruct(Yajy _ _ _ _ _ Rel E)as(w&halt&trace). exists w. split;[exact halt|]. split;[exact trace|].
change(labSem.set_clock ticks(align_dm(align_sdm orig)))with(align_dm(align_sdm(labSem.set_clock ticks orig))).
rewrite(YhwA cost(labSem.set_clock ticks orig)dim).
exact(YhwG cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.

End Entry.
End Qdr7.

Module Qdr8.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qdqy.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked:labels_ok measured_sections.
Proof. split;vm_compute;reflexivity. Qed.
Lemma guest_calling_convention:
EVERY(fun p=>call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute;reflexivity. Qed.
Lemma guest_entry_pc:loc_to_pc 0 0 measured_sections=Some 0.
Proof. vm_compute;reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F)co save regs0:
labSem.code s=measured_sections ->
ptr_reg s=10 ->len_reg s=11 ->ptr2_reg s=12 ->len2_reg s=13 ->link_reg s=1 ->
~failed s -> (forall i,FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in(cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save ->io_regs s n i k=None) ->
(forall k n,k IN save ->cc_regs s n k=None) ->
(forall x,x IN mem_domain s ->w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s ->w2n x MOD 8=0) ->
state_rel(make_init(fromAList metered)co regs0 save s)s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H;rewrite lookup_fromAList in H. split.
+rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map,Forall_forall in A. exact(A _(ALOOKUP_In _ _ _ H)).
+rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with|- _/\ _=>split end;try assumption;try(rewrite link,len;discriminate);try(rewrite link,ptr;discriminate);
try(rewrite link,len2;discriminate);try(rewrite link,ptr2;discriminate).
+intros i. destruct(co i)as[cfg[ps bs]]eqn:E. specialize(empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+rewrite cod;exact(proj1(labels_ok_imp _ guest_labels_checked)).
+unfold good_dimindex;vm_compute;auto.
Qed.
End Qdr8.

Module Qdr9.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import Qa3z Qa40.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qa1t.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import Qa41 Qa42 Qa1v Qa43 Qnh.
Import LabPrice Qa1m Qa1q Qa1u Qa1s Qa44.
Local Opaque YQp Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QcIb QcIg QcIj QcIm Qdr7 Qdr8 Qdqy.
Definition guest_lab_start input ms:=
align_dm(align_sdm(make_init(machineConfig baselineSubmission) (sourceFfi input)bootstrapEndpoint
(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain ms measured_sections(lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w 3788(fun _=>(YQp,[])))).

Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite<- Sections.sections_eq. exact erased. Qed.


 
Theorem weighted_run_halts cost input ms ticks out u:Yhvy cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->
Yhuz input ms(YHQ cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast&mem&ptr&dm&sdm&Hp&Hgis&Hshared&A2&A4&Ab&le&room&disj&B0&B1&B2&B3&B4&bits&names&meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok&mmio&size).
destruct Yak4 as(_&F&Sh).
assert(pos:lab_to_target.pos YQp=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaNs(filter_skip Sections.sections)nativeCode YQp Yak5)as P.
change(lab_to_target.pos YaNs)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YQp,[])) (labels YQp) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YQp,[]))
YaNs YQp ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact Yak2|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact Yak5|];split;[exact F|];
split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact Yak3|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
measured_sections filtered_same ticks out u run)as(layout&labs&check&machine&tie&v&halt&trace&light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _=>set(st:=s)in*;set(p:=pc)in*;set(aa:=a)in*end.
pose proof(Yhvv cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine))
(Yhvz cost layout labs checked check))as covered.
destruct(Yhw6 cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt
ltac:(discriminate)mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps&ms' &B&done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qdr9.

Module QdrA.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qdqy Qdr8 Qdr9.
Local Opaque metered measured_sections.
Definition named_start input ms:=
stack_to_labProof.make_init(fromAList metered)stack_oracle(MAP(stack_names.find_name YOm) [2;3;4])Yak6(guest_lab_start input ms).
Lemma named_start_related input ms:stack_to_labProof.state_rel(named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed;try reflexivity;try discriminate.
- change(~(1 IN Yak6)). unfold Yak6;rewrite<-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
Qed.
Lemma named_entry_location input ms:loc_to_pc 0 0(labSem.code(guest_lab_start input ms))=Some(pc(guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End QdrA.

Module QdrB.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory HeaderInstallation BitmapSeparation InstallationDomains PanInstallation ArtifactFacts.
Import Parameters BaselineArtifactLayout.
Import Configuration.
Import asmProps.
Import targetSem.
Import stack_removeProof.
Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic.

Local Opaque nativeCode bitmaps installedMemory packedWordMemory bootstrapEndpoint.
Import Qa46 Qdr9.
Theorem guest_memory_setup input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.memory_assumption YOm bitmaps 0(guest_lab_start input ms).
Proof.
intros R. destruct bootstrap_endpoint_heap_registers as(_&H11&H12&H13).
destruct R as(_&Hpc&_). rewrite bootstrap_endpoint_pc in Hpc.
exists(n2w sourceBase),(n2w stackStart),(n2w ramEnd),(n2w(initDataRam+24)).
split;[change(Word(asmSem.regs bootstrapEndpoint 11)=Word(n2w sourceBase));rewrite H11;reflexivity|].
split;[change(Word(asmSem.regs bootstrapEndpoint 12)=Word(n2w stackStart));rewrite H12;reflexivity|].
split;[change(Word(asmSem.regs bootstrapEndpoint 13)=Word(n2w ramEnd));rewrite H13;reflexivity|].
change(labSem.mem(guest_lab_start input ms))with(packedWordMemory installedMemory).
split;[exact(installed_source_header_word 0 ltac:(lia))|].
split;[rewrite baseline_bitmap_end_address;exact(installed_source_header_word 1 ltac:(lia))|].
split;[rewrite(proj1(proj2 original_literal_sizes));exact(installed_source_header_word 2 ltac:(lia))|].
change(wordSem.position(labSem.code_buffer(guest_lab_start input ms)))with(get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w.
change(wordSem.space_left(labSem.code_buffer(guest_lab_start input ms)))with 3788.
rewrite Hpc,(proj1 original_literal_sizes).
split;[exact(installed_source_header_word 3 ltac:(lia))|].
split;[exact(installed_source_header_word 4 ltac:(lia))|].
split;[reflexivity|]. do 5(split;[vm_compute;reflexivity|]).
change(labSem.mem_domain(guest_lab_start input ms))with(baselineDataDomain INTER(fun w=>byte_aligned w)).
replace(baselineDataDomain INTER(fun w=>byte_aligned w))with
(((fun w:word 64=>byte_aligned w)INTER baselineBitmapByteDomain)UNION(baselineHeapStackDomain INTER(fun w=>byte_aligned w))).
2: { exact(rearrange baselineHeapStackDomain baselineBitmapByteDomain byte_aligned). }
apply pan_to_targetProof.STAR_same_memory;[apply baseline_bitmap_installed_separation|exact Yak8|].
apply Yak7,baseline_bitmap_heap_stack_disjoint.
Qed.
End QdrB.

Module QdrC.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import Qdqy Qdr9 QdrA Qdr0 Qdr2 Qdr1.
Local Opaque metered ds measured_removed allocated.
Lemma checked_guest_stack:stack_to_labProof.good_code YyH ds.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms:=
stack_namesProof.make_init YOm(fromAList measured_removed)stack_oracle(named_start input ms).
Lemma named_discharge input ms:
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location stack_oracle allocated(removed_start input ms).
Proof.
pose proof(stack_to_labProof.initialization_discharge YOm(backend.data_conf baselineBackendConfig)false(asm.addr_offset ac)
YHc YCy YyH bvl_to_bvi.InitGlobals_location ds stack_oracle
(fromAList metered)stack_oracle Yak6(guest_lab_start input ms)checked_guest_stack)as D.
assert(saved:EVERY(fun r=>@bool_decide(stack_names.find_name YOm(r+YyH-2)IN Yak6) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as[<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize(D ltac:(intros;repeat split;reflexivity)ltac:(vm_compute;discriminate)ltac:(vm_compute;discriminate)riscv_names_bijective saved).
rewrite Qdr0.raw_eq,Qdr1.allocated_eq in D.
unfold removed_start,named_start. rewrite<-Qdr1.removed_eq. exact D.
Qed.

Import QdrB.
Lemma removed_memory_setup input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these(removed_start input ms)bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact(guest_memory_setup input ms R)].
Qed.

Definition allocated_start input ms:=
stack_removeProof.make_init_any YHc YCy bitmaps 0 stack_oracle false(asm.addr_offset ac)
YyH(fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms:=guest_raw_input stack_oracle(allocated_start input ms).
Definition word_oracle(_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) :=
((LENGTH bitmaps,YQp),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.full_make_init(backend.stack_conf baselineBackendConfig)YS5 YCy
YyH(asm.addr_offset ac)bitmaps ds(guest_lab_start input ms)Yak6 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold YS5. rewrite Qdr0.raw_eq,Qdr1.allocated_eq.
change(stack_to_lab.jump(backend.stack_conf baselineBackendConfig))with false.
fold YHc.
fold YCy YyH.

assert(cd:stack_remove.compile false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location allocated=measured_removed)by exact Qdr1.removed_eq.
rewrite cd.
fold YOm. rewrite Qdr1.renamed_eq.

change(stack_removeProof.make_init_opt YHc YCy bitmaps 0 stack_oracle false(asm.addr_offset ac)
YyH(fromAList allocated) (removed_start input ms)=Some v)in opt.
match goal with|- (stack_allocProof.make_init _ _ _(stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _(stack_namesProof.make_init _ _ ?o2(stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) =_=>
change o1 with stack_oracle;change o2 with stack_oracle;change o3 with stack_oracle;
assert(E:rs=MAP(stack_names.find_name YOm) [2;3;4])by(vm_compute;reflexivity);try rewrite E
end.
fold(named_start input ms). fold(removed_start input ms).

refine(f_equal(fun x=> (compiled_stack_start input ms,x))_). change(stack_removeProof.make_init_opt YHc YCy bitmaps 0 stack_oracle false(asm.addr_offset ac)YyH(fromAList allocated) (removed_start input ms)=Some(allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->
comp_semantics.init_state_ok ac CompilerConfig.regs(compiled_stack_start input ms)word_oracle.
Proof.
intro R. eapply(stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps(List.tl bitmaps)word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact(concrete_full_init input ms R)].
Qed.
End QdrC.

Module QdrD.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qa4l.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qdr9 QdrA QdrC.
Lemma installed_read_pointers input ms:
stack_removeProof.read_pointers(removed_start input ms) = (n2w sourceBase,(n2w stackStart,n2w ramEnd)).
Proof.
assert(reg:forall r,In r[2;3;4] ->FLOOKUP(stackSem.regs(removed_start input ms))r=
Some(labSem.read_reg(stack_names.find_name YOm r) (guest_lab_start input ms))).
{ intros r H. apply stack_to_labProof.initial_renamed_regs; [apply riscv_names_bijective|exact H]. }
unfold stack_removeProof.read_pointers;rewrite(reg 2),(reg 3),(reg 4)by(simpl;auto).
destruct bootstrap_endpoint_heap_registers as(_&A&B&C).
change((asmSem.regs bootstrapEndpoint 11,(asmSem.regs bootstrapEndpoint 12,asmSem.regs bootstrapEndpoint 13)) = (n2w sourceBase,(n2w stackStart,n2w ramEnd))).
rewrite A,B,C;reflexivity.
Qed.
Lemma opt_init_limits {a c F} gen mh bm dsp co jump off k cd(s t:stackSem.state a c F) :
stack_removeProof.make_init_opt gen mh bm dsp co jump off k cd s=Some t ->
stack_removeProof.stack_heap_limit_ok t(stack_removeProof.get_stack_heap_limit mh(stack_removeProof.read_pointers s)).
Proof.
unfold stack_removeProof.make_init_opt.
destruct(evaluate _)as[[r|]u];[discriminate|].
destruct(classical_dec _)as[H|H];[|discriminate].
intro E;injection E as<-.
destruct H as(curr&other&bp&len&H).
do 17 destruct H as[_ H];exact(proj1 H).
Qed.
Lemma installed_limits input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stack_removeProof.stack_heap_limit_ok(allocated_start input ms) (2097104,1944059904).
Proof.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
pose proof(opt_init_limits _ _ _ _ _ _ _ _ _ _ _ opt)as H.
rewrite installed_read_pointers in H.
assert(E:stack_removeProof.get_stack_heap_limit YCy((n2w sourceBase:word 64),(n2w stackStart,n2w ramEnd))=(2097104,1944059904))by(vm_compute;reflexivity).
rewrite E in H.
unfold allocated_start,stack_removeProof.make_init_any;rewrite opt;exact H.
Qed.
End QdrD.

Module QdrE.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.



Import Qdqy Qdr2 Qdr0.
Definition stack_result:= (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions:EVERY(fun '(n,(m,prg)) =>wordConvs.flat_exp_conventions prg&&
wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)measured_words.
Proof. vm_compute;reflexivity. Qed.
End QdrE.

Module QdrF.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qdr0 Qdr2 QdrC QdrE.
Definition compiled_word_start input ms:=
comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList measured_words)word_oracle.
Local Opaque allocated_start stack_removeProof.make_init_any.
Lemma raw_input_bitmaps {c F} co(s:stackSem.state 64 c F) :
stackSem.bitmaps(guest_raw_input co s)=stackSem.bitmaps s.
Proof. reflexivity. Qed.
Lemma installed_stack_bitmaps input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stackSem.bitmaps(compiled_stack_start input ms)=Artifacts.bitmaps.
Proof.
unfold compiled_stack_start;rewrite raw_input_bitmaps.
Local Transparent allocated_start. unfold allocated_start;rewrite stack_removeProof.make_init_any_bitmaps.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
rewrite opt;reflexivity.
Qed.
Local Opaque allocated_start.
Lemma raw_input_code {c F} co(s:stackSem.state 64 c F) :
stackSem.code(guest_raw_input co s)=fromAList ds.
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0(compiled_word_start input ms) (compiled_stack_start input ms) []0.
Proof.
unfold compiled_word_start. apply YalW.
rewrite stack_result_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact(initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite(installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert(E:fst Stack.stackResult=Artifacts.bitmaps)by(vm_compute;reflexivity).
change(isPREFIX(fst Stack.stackResult)Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End QdrF.

Module QdrG.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qdqx Qdr3 QdrC QdrF.
Definition compiled_word_start input ms:=
comp_semantics.make_init ac CompilerConfig.regs(compiled_stack_start input ms) (fromAList measured_words)word_oracle.
End QdrG.

Module QdrH.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qa4l.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qdr9 QdrA QdrC QdrD.
Lemma installed_heap input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let s:=allocated_start input ms in
FLOOKUP(stackSem.store s)stackLang.CurrHeap=Some(Word(n2w sourceBase)) /\
stackSem.mdomain s=YalX/\
stackSem.sh_mdomain s=stackSem.sh_mdomain(removed_start input ms) /\
(forall a,a IN YalX ->stackSem.memory s a=stackSem.memory(removed_start input ms)a).
Proof.
intros s. set(s2:=removed_start input ms).
pose proof(named_discharge input ms)as HD.
pose proof(removed_memory_setup input ms R)as HP.
pose proof(pan_to_targetProof.init_code_pre_from_initialization _ _ _ _ _ _ _ _ _ _ _ HD HP)as Pre.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _(conj HD HP))as(v&opt&_).
destruct HD as(HEv&HOrc&HCo&HCd&Hsp8&HOne&HSaved&HNoStack&HNoStore&HNoAlloc&HMaxHeap).
assert(CR:stack_removeProof.code_rel false(addr_offset ac)YyH(fromAList Qdr1.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert(Err:lookup stack_remove.stack_err_lab(stackSem.code s2)=Some(stack_remove.halt_inst(n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof(stack_removeProof.init_code_thm YHc YCy YyH bitmaps 0 s2 false(addr_offset ac) (fromAList Qdr1.allocated)stack_oracle(conj Pre(conj CR(conj HCo(conj HOrc(conj Err HMaxHeap))))))as Facts.
fold s2 in Facts,opt.
destruct(stackSem.evaluate(stack_remove.init_code YHc YCy YyH,s2))as[[res|]t]eqn:E;[contradiction|].
destruct Facts as((w2&w3&w4&R2&A2&O2&R4&A4&L24&O4&O3&R3) &Rel&F&Init&Md&Sh&Mem).
assert(ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn[THE wordSem.theWord]in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert(bound:=O3 ltac:(repeat split;vm_compute;reflexivity||discriminate)).
set(red:=stack_removeProof.init_reduce YHc false(addr_offset ac)YyH(fromAList Qdr1.allocated)bitmaps 0 stack_oracle t).
assert(eqs:s=red).
{ unfold s,allocated_start,stack_removeProof.make_init_any. fold s2. rewrite opt.
exact(YalY _ _ _ _ _ _ _ _ _ _ _ _ E opt). }
fold red in Rel,Mem. rewrite eqs.
assert(dom:stackSem.mdomain red=YalX).
{ unfold red,stack_removeProof.init_reduce;cbv zeta;cbn[stackSem.mdomain].
rewrite(stack_removeProof.FAPPLY_SOME _ _ _ O2),(stack_removeProof.FAPPLY_SOME _ _ _ bound).
cbn[wordSem.theWord]. unfold YalX;f_equal;vm_compute;reflexivity. }
split.
- unfold stack_removeProof.state_rel in Rel. destruct Rel as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Curr&_).
rewrite<-Curr;exact O2.
- split;[exact dom|]. split;[symmetry;exact Sh|].
intros a H. symmetry;apply(proj1(fun2set_eq _ _ _)Mem);rewrite dom;exact H.
Qed.
End QdrH.

Module QdrI.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qa4l.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qa4o Qdr4 Qdr0 Qdr3 Qdr9 QdrC QdrD QdrG QdrH.
Definition metered_initial input mem k target_mem:=
let s:=Yakr input mem k target_mem in
@loopSem.mk_state 64 HostMemory(loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s)k(fromAList Ylmr)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList Ylmr)(fromAList Ylms).
Proof.
intros i args p L;split.
- rewrite<-Ylmt;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY(fun f=>ALL_DISTINCT(fst(snd f)))Ylmr)by(vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem(w:wordSem.state 64 c HostMemory)len:
let s:=metered_initial input mem(wordSem.clock w) (wordSem.memory w)in
wordSem.mdomain w=loopSem.mdomain s ->wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s ->wordSem.ffi w=loopSem.ffi s ->
FLOOKUP(wordSem.store w)stackLang.CurrHeap=Some(Word(loopSem.base_addr s)) ->
FLOOKUP(wordSem.store w)stackLang.HeapLength=Some(Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList Ylms ->loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad;discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms:=wordSem.set_code(fromAList Ylms) (compiled_word_start input ms).
Lemma initial_fields {c F} co(s:stackSem.state 64 c F) :
let t:=Qdr2.guest_raw_input co s in
stackSem.mdomain t=stackSem.mdomain s/\ stackSem.sh_mdomain t=stackSem.sh_mdomain s/\
stackSem.memory t=stackSem.memory s/\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
crep_to_loopProof.mem_rel Y21(wordSem.memory(unoptimized_word_start input ms))
(crepSem.memaddrs(YDC input Y21)).
Proof.
destruct(installed_heap input ms R)as(_&_&_&M).
intros a H;rewrite<- Yala in H.
change(packedWordMemory installedMemory a=stackSem.memory(Qdr2.guest_raw_input stack_oracle(allocated_start input ms))a).
rewrite(proj1(proj2(proj2(initial_fields stack_oracle(allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel
(metered_initial input Y21(wordSem.clock w) (wordSem.memory w))w.
Proof.
intros w;apply(guest_word_state_rel _ _ _(n2w 1944059904*bytes_in_word)%w).
all:pose proof(initial_fields stack_oracle(allocated_start input ms))as(Md&Sd&Sm&St).
- change(stackSem.mdomain(Qdr2.guest_raw_input stack_oracle(allocated_start input ms))=crepSem.memaddrs(YDC input Y21)).
rewrite Md,(proj1(proj2(installed_heap input ms R)));apply Yala.
- change(stackSem.sh_mdomain(Qdr2.guest_raw_input stack_oracle(allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1(proj2(proj2(installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change(stackSem.be(compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof(pan_to_targetProof.full_make_init_be(backend.stack_conf baselineBackendConfig)YS5 YCy YyH(addr_offset ac)bitmaps Qdr0.ds(guest_lab_start input ms)Yak6 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(stackSem.ffi(compiled_stack_start input ms)=sourceFfi input).
pose proof(stack_to_labProof.full_make_init_ffi(backend.stack_conf baselineBackendConfig)YS5 YCy YyH
(addr_offset ac)bitmaps Qdr0.ds(guest_lab_start input ms)Yak6 0 stack_oracle)as H.
rewrite(concrete_full_init input ms R)in H;exact H.
- change(FLOOKUP(stackSem.store(Qdr2.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_heap input ms R)).
- change(FLOOKUP(stackSem.store(Qdr2.guest_raw_input stack_oracle(allocated_start input ms)) \\ stackLang.Handler)stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact(proj1(installed_limits input ms R)).
- change((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End QdrI.

Module QdrJ.
Import Base.
Import sptree alist.
Import list.
Import wordLang word_depth.

Import Qdql Qdr3.

Open Scope N_scope.
Definition table:=spt(N*prog 64).
Definition charges(u v:table):Prop:=forall i,
lookup i v=option_map(fun '(n,p)=>(n,wticks(bill i)p)) (lookup i u).
Lemma loaded:charges(fromAList WordPipeline.optimized)(fromAList measured_words).
Proof.
unfold charges,measured_words;intro i;rewrite !lookup_fromAList.
generalize WordPipeline.optimized. induction l as[|[j[n p]]l IH];[reflexivity|].
cbn[List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma deleted u v d:charges u v ->charges(delete d u)(delete d v).
Proof. intros H i;rewrite !lookup_delete,H;destruct(decide _);reflexivity. Qed.
Lemma Ylmy u i ns m k p:call_graph u i ns m(wticks k p)=call_graph u i ns m p.
Proof.
destruct(@call_graph_eqns 64)as(A&_&_&_&_&_&_&L).
induction k;[reflexivity|].
cbn[wticks Qdr2.wticks];rewrite A,IHk. specialize(L u i ns m Tick);cbn beta iota in L;rewrite L.
unfold mk_Branch;repeat destruct(decide _);congruence.
Qed.
Lemma Ylmz m(u v:table)i ns p:charges u v ->
call_graph v i ns m p=call_graph u i ns m p.
Proof.
destruct(@call_graph_eqns 64)as(A&B&C&D&E&F&G&L).
remember(size u)as x;revert u v i ns p Heqx.
induction x as[x IH]using(well_founded_induction N.lt_wf_0).
intros u v i ns p X H;remember(m-LENGTH ns)as y;revert ns i p Heqy.
induction y as[y J]using(well_founded_induction N.lt_wf_0).
intros ns i p Y.
induction p using wordConvs.prog_nested_ind;
try solve[rewrite !A||rewrite !B||rewrite !D||rewrite !E||rewrite !F||rewrite !G;congruence];
try solve[match goal with|- call_graph _ _ _ _ ?t=_=>exact(eq_trans(L v i ns m t)(eq_sym(L u i ns m t)))end].
rewrite !C. destruct dest as[d|];[|reflexivity].
rewrite H. destruct(lookup d u)as[[w b]|]eqn:U;[|reflexivity]. cbn[option_map].
destruct ret as[[z[z1[cont[j k]]]]|].
- assert(S:call_graph(delete d v)d[d]m b=call_graph(delete d u)d[d]m b).
{ refine(IH(size(delete d u))_ _ _ _ _ _ eq_refl(deleted _ _ d H)).
rewrite X,size_delete;destruct(decide(lookup d u=None));[congruence|].
pose proof(lookup_size _ _ _ U);lia. }
destruct h as[[z2[eh[j2 k2]]]|];cbn beta iota zeta in*;rewrite ?Bool.andb_false_r,Ylmy,S;repeat match goal with Eq:call_graph v _ _ _ _=_|- _=>rewrite Eq end;reflexivity.
- destruct(LENGTH ns<? m)eqn:K;[|reflexivity].
apply N.ltb_lt in K. assert(Lt:m-LENGTH(d::ns)<y). 2:{ rewrite Ylmy,(J _ Lt _ d b eq_refl);reflexivity. }
unfold LENGTH in*;cbn[length];lia.
Qed.

Lemma Yln0 i:full_call_graph i(fromAList measured_words)=full_call_graph i(fromAList WordPipeline.optimized).
Proof.
assert(Q:size(fromAList measured_words)=size(fromAList WordPipeline.optimized))by(vm_compute;reflexivity).
unfold full_call_graph;rewrite Q,(loaded i).
destruct(lookup i(fromAList WordPipeline.optimized))as[[k p]|];[|reflexivity].
cbn[option_map];rewrite Ylmy, (Ylmz _ _ _ _ _ _ loaded);reflexivity.
Qed.
End QdrJ.

Module QdrK.
 
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import list_to_set.
Import lastn.
Import option pair.
Import combin.
Import words byte.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import mlstring.
Import ffi.
Import asm.
Import reg_alloc.
Import backend_common stackLang wordLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
Import wordSem wordConvs.
Import consts consts_with clock dec_clock code permute_swap stack_swap.
Import word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof.
Open Scope N_scope.

Import word_to_wordProof.
Section Correct.
Context {a:N} {c ffi_t:Type}.
Local Abbreviation state:= (state a c ffi_t).
Local Abbreviation compile_fun:=
(c ->list(N* (N*prog a)) ->option(list word8* (list(word a) *c))).
Definition Yln1(len:N)(prog prog':wordLang.prog a) :=forall st:state,
domain(locals st) =set(even_list len) ->gc_fun_const_ok(gc_fun st) ->
exists perm',
let '(res,rst) :=evaluate(prog,set_permute perm' st)in
if bool_decide(res=SOME Error)then True else
let '(res',rcst) :=evaluate(prog',st)in
res=res' /\ word_state_eq_rel rst rcst/\
match res with
|NONE=>True
|SOME(Break _) =>True
|SOME(Continue _) =>True
|SOME _=>locals rst=locals rcst
end.

Definition code_rel(src dst:num_map(N*prog a)) :=
forall i n p,lookup i src=Some(n,p) ->
exists q,lookup i dst=Some(n,q) /\ Yln1 n p q/\ no_install q/\ no_alloc q.
Lemma Yln2(st:state)l o1 o' x args prog locsize:
code_rel(code st)l ->
find_code o1(add_ret_loc o' x) (code st) (state_stack_size st) =SOME(args, (prog,locsize)) ->
exists q,Yln1(LENGTH args)prog q/\ (no_install q/\ no_alloc q) /\
find_code o1(add_ret_loc o' x)l(state_stack_size st) =SOME(args, (q,locsize)).
Proof.
intros Hc Hf. destruct o1 as[p|];unfold find_code in*.
- destruct(lookup p(code st))as[[ar e]|]eqn:E; [|discriminate].
destruct(LENGTH(add_ret_loc o' x) =? ar)eqn:El; [|discriminate]. injection Hf as<- <- <-.
destruct(Hc _ _ _ E)as(q&Hl&Sim&K). apply N.eqb_eq in El.
exists q;split;[rewrite El;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El,N.eqb_refl. reflexivity.
- destruct(bool_decide(add_ret_loc o' x= []))eqn:Eb; [discriminate|].
destruct(LAST(add_ret_loc o' x))as[w|loc n]eqn:Ela; [discriminate|].
destruct(n=? 0); [|discriminate].
destruct(lookup loc(code st))as[[ar e]|]eqn:E; [|discriminate].
destruct(LENGTH(add_ret_loc o' x) =? ar+1)eqn:El; [|discriminate]. injection Hf as<- <- <-.
destruct(Hc _ _ _ E)as(q&Hl&Sim&K). apply N.eqb_eq in El.
assert(Hne:add_ret_loc o' x<> [])by(intros H;assert(Hb:bool_decide(add_ret_loc o' x= []) =true)by(apply bool_decide_spec,H);congruence).
assert(Hfl:LENGTH(FRONT(add_ret_loc o' x)) =ar)by(pose proof(LENGTH_FRONT_succ _ Hne);lia).
exists q;split;[rewrite Hfl;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El,N.eqb_refl. reflexivity.
Qed.
Local Definition nrel(cc:compile_fun) (rst rst1:state) :Prop:=
code_rel(code rst) (code rst1) /\ domain(code rst) =domain(code rst1) /\
rst1=tgo cc(code rst1) (compile_oracle rst)rst.

Lemma nrel_intro cc l(st s' :state) :
code s' =code st ->compile_oracle s' =compile_oracle st ->
code_rel(code st)l ->domain(code st) =domain l ->
nrel cc s' (tgo cc l(compile_oracle st)s').
Proof.
intros Hc Ho Hr Hd. unfold nrel. cbn[code tgo set_compile set_compile_oracle set_code].
rewrite Hc,Ho. auto.
Qed.

Lemma nrel_tc cc(s1 s2:state)t k:
nrel cc s1 s2 ->nrel cc(set_termdep t(set_clock k s1)) (set_termdep t(set_clock k s2)).
Proof. intros(H1&H2&H3). split; [exact H1|split; [exact H2|]]. rewrite H3 at 1. reflexivity. Qed.

Lemma nrel_code cc(s1 s2:state) :nrel cc s1 s2 ->s2=tgo cc(code s2) (compile_oracle s1)s1.
Proof. intros(_&_&H). exact H. Qed.

Lemma nrel_f cc(s1 s2:state) (f:state ->state) :
(forall s,code(f s) =code s) -> (forall s,compile_oracle(f s) =compile_oracle s) ->
(forall l' o' s,f(tgo cc l' o' s) =tgo cc l' o' (f s)) ->
nrel cc s1 s2 ->nrel cc(f s1) (f s2).
Proof.
intros Hc Ho Ht(H1&H2&H3). set(L:=code s2)in*. rewrite H3,Ht. unfold nrel.
cbn[code tgo set_compile set_compile_oracle set_code]. rewrite Hc,Ho. auto.
Qed.

Lemma nrel_flush cc b(s1 s2:state) :nrel cc s1 s2 ->nrel cc(flush_state b s1) (flush_state b s2).
Proof. apply nrel_f; [destruct b;reflexivity..|intros;apply tgo_flush_state]. Qed.
Lemma nrel_set_locals cc e(s1 s2:state) :nrel cc s1 s2 ->nrel cc(set_locals e s1) (set_locals e s2).
Proof. apply nrel_f; [reflexivity..|intros;apply tgo_set_locals]. Qed.



Local Definition NI(st:state) (p:prog a) :Prop:=
no_install p/\ no_alloc p/\ no_install_code(code st) /\ no_alloc_code(code st).

Local Definition ni_goal(x:prog a*state) :Prop:=
forall l cc,
code_rel(code(snd x))l ->domain(code(snd x)) =domain l ->
compile(snd x) =cc ->gc_fun_const_ok(gc_fun(snd x)) ->NI(snd x) (fst x) ->
exists perm',
let '(res,rst) :=evaluate(fst x,set_permute perm' (snd x))in
if bool_decide(res=SOME Error)then True else
let '(res1,rst1) :=evaluate(fst x,tgo cc l(compile_oracle(snd x)) (snd x))in
res1=res/\ nrel cc rst rst1.

Ltac cs_const:=
unfold set_var,set_vars,unset_var,set_store,flush_state,dec_clock,set_fp_var in*;
cbn[code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer
set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];
first[reflexivity
|match goal with
|E:inst _ _=SOME _|- _=>pose proof(inst_const_full _ _ _ E)
|E:mem_store _ _ _=SOME _|- _=>pose proof(mem_store_const _ _ _ _ E)
|E:jump_exc _=SOME _|- _=>pose proof(jump_exc_const _ _ _ E)
|E:alloc _ _ _=_|- _=>pose proof(alloc_code_gc_fun_const _ _ _ _ _ E)
|E:share_inst _ _ _ _=_|- _=>pose proof(share_inst_const _ _ _ _ _ _ E)
end;tauto].

Ltac bd_simp:=
repeat match goal with
| |- context[@bool_decide(?u= ?v) ?d] =>
first[replace(@bool_decide(u=v)d)with false
by(symmetry;apply Bool.not_true_iff_false;intros Hbd;apply bool_decide_spec in Hbd;discriminate)
|replace(@bool_decide(u=v)d)with true by(symmetry;apply bool_decide_spec;reflexivity) ]
end.

Ltac cs_loop:=
repeat first
[progress bd_simp;cbn beta iota zeta
|match goal with
| |- context[match ?x with _=>_ end] =>
lazymatch x with
|context[tgo] =>fail
|context[evaluate] =>fail
|context[match _ with _=>_ end] =>fail
|_=>let E:=fresh "E" in destruct x eqn:E;
cbn[PAIR_MAP OPTION_MAP I]in*;autorewrite with tgo_db wdp
end
end].

Ltac cs_cases:=
repeat match goal with
|E: ?X= ?v|- _=>
lazymatch v with
|true=>idtac|false=>idtac|SOME _=>idtac|NONE=>idtac
end;
lazymatch goal with|- context[X] =>idtac end;
rewrite E;cbn beta iota zeta
end.

Ltac cs_go st stt Hsrc E1 F1:=
rewrite(evaluate_eqn _(set_permute _ st)), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];
autorewrite with tgo_db wdp;cs_cases;autorewrite with tgo_db wdp;
rewrite !fix_clock_evaluate,Hsrc;fold stt;rewrite E1, ?F1;
autorewrite with tgo_db wdp;cs_cases;cbn beta iota zeta.

Ltac ni_fin:=
cbn beta iota zeta;bd_simp;cbn beta iota zeta;
first[exact Logic.I
|match goal with|- (if ?b then True else _) =>destruct b; [exact Logic.I|]end;
split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption]
|split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_simple st:=
exists(permute st);rewrite rm_perm;
rewrite(evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];
autorewrite with tgo_db;
repeat match goal with
| |- context[match ?x with _=>_ end] =>
lazymatch x with
|context[tgo] =>fail
|context[match _ with _=>_ end] =>fail
|_=>let E:=fresh "E" in destruct x eqn:E;
cbn[PAIR_MAP OPTION_MAP I]in*;autorewrite with tgo_db
end
end;
cbn[PAIR_MAP OPTION_MAP I];
first[exact Logic.I
|split; [reflexivity|];apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_err st:=
exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));cbn[evaluate_body];
autorewrite with tgo_db;bd_simp;cs_cases;autorewrite with tgo_db;ni_fin.

Ltac ni_prog:=
first[assumption
|match goal with H:no_install ?p/\ no_alloc ?p|- _=>first[exact(proj1 H) |exact(proj2 H)]end
|match goal with H:NI _ _|- _=>
let Hi:=fresh in let Ha:=fresh in destruct H as(Hi&Ha&_);
unfold no_install,no_alloc in*;cbn[not_created_subprogs]in Hi,Ha;tauto end].

Ltac ni_code:=
cbn[code set_var set_vars set_locals set_permute set_termdep set_clock dec_clock call_env set_stack_max
set_locals_size];
repeat(match goal with H:code ?X=code ?Y|- context[code ?X] =>progress rewrite H end);
match goal with H:NI _ _|- _=>first[exact(proj1(proj2(proj2 H))) |exact(proj2(proj2(proj2 H))) ]end.

Ltac ni_tac:=
cbn[fst snd];unfold NI;split; [ni_prog|split; [ni_prog|split;ni_code]].

Theorem ni_main:forall x,ni_goal x.
Proof.
intros x;induction x as[[p st]IH]using(well_founded_induction eval_lt_wf).
unfold ni_goal. intros l cc Hcr Hdom Hcomp Hgc Hni. cbn[fst snd]in*.
destruct p.
all:try(ni_simple st;fail).
 
- destruct(termdep st=? 0)eqn:Et.
{ exists(permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Et. cbn. exact Logic.I. }
set(st' :=set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a)st)).
assert(Hlt:eval_lt(p,st') (MustTerminate p,st))
by(unfold eval_lt,st';cbn;apply N.eqb_neq in Et;left;lia).
destruct(IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
autorewrite with tgo_db. cbn[termdep set_permute]. rewrite Et.
change(set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a) (set_permute perm st)))
with(set_permute perm st').
change(tgo cc l((compile_oracle st)) (set_termdep(termdep st - 1) (set_clock(MustTerminate_limit a)st)))
with(tgo cc l((compile_oracle st'))st').
destruct(evaluate(p,set_permute perm st'))as[r1 s1]eqn:E1.
destruct(bool_decide(r1=SOME Error))eqn:Eb.
{ destruct(bool_decide(r1=SOME TimeOut));cbn beta iota zeta; [exact Logic.I|]. rewrite Eb. exact Logic.I. }
destruct(evaluate(p,tgo cc l((compile_oracle st'))st'))as[r2 s2]eqn:E2. destruct H as[->Hs].
destruct(bool_decide(r1=SOME TimeOut));cbn beta iota zeta; [exact Logic.I|]. rewrite Eb.
split; [reflexivity|]. apply nrel_tc,Hs.
 
- rename o into ret,o0 into dest,l0 into args,o1 into hdl.
destruct(get_vars args st)as[xs|]eqn:Egv; [|ni_err st].
destruct(bad_dest_args dest args)eqn:Ebd; [ni_err st|].
destruct(find_code dest(add_ret_loc ret xs) (code st) (state_stack_size st))as[[args1[prog ss]]|]eqn:Efc;
[|ni_err st].
destruct(Yln2 st l _ _ _ _ _ _ Hcr Efc)as(prog' &Hsnd&Hnp&Efc').
destruct ret as[[rn[names[rh[l1 l2]]]]|].
2: {
destruct hdl as[hh|]; [ni_err st|].
destruct(clock st=? 0)eqn:Ec0; [ni_err st|].
set(stt:=call_env args1 ss(dec_clock st)).
assert(Hlt:eval_lt(prog',stt) (Call NONE dest args NONE,st))
by(unfold eval_lt,stt,call_env,dec_clock;cbn;apply N.eqb_neq in Ec0;right;split; [reflexivity|left;lia]).
destruct(IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
change(compile_oracle stt)with(compile_oracle st)in H1.
destruct(Hsnd(set_permute perm1 stt)
ltac:(apply domain_fromList2_even)Hgc)as[perm2 H2].
rewrite set_permute_set_permute in H2.
destruct(evaluate(prog,set_permute perm2 stt))as[r0 s1]eqn:E2.
destruct(bool_decide(r0=SOME Error))eqn:Eb0.
{ exists perm2. rewrite(evaluate_eqn _(set_permute perm2 st)). cbn[evaluate_body]. autorewrite with wdp.
rewrite Egv,Ebd,Efc. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm2(dec_clock st)))with(set_permute perm2 stt). rewrite E2.
apply bool_decide_spec in Eb0. subst r0. cbn. exact Logic.I. }
destruct(evaluate(prog',set_permute perm1 stt))as[r c1]eqn:E1.
destruct H2 as(<- &Hw&Hloc).
rewrite Eb0 in H1.
destruct(evaluate(prog',tgo cc l((compile_oracle st))stt))as[r1 t1]eqn:F1. destruct H1 as[->Hs].
destruct(bad_fun_return r0)eqn:Ebf.
{ exists perm2. rewrite(evaluate_eqn _(set_permute perm2 st)). cbn[evaluate_body]. autorewrite with wdp.
rewrite Egv,Ebd,Efc. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm2(dec_clock st)))with(set_permute perm2 stt). rewrite E2,Ebf.
cbn beta iota zeta. rewrite(bdt(SOME(@Error a) =SOME Error)eq_refl). exact Logic.I. }
assert(Hl1:locals s1=locals c1)by(destruct r0 as[[]|];cbn in Ebf;try discriminate;exact Hloc).
pose proof(permute_swap_lemma prog(set_permute perm2 stt) (permute c1))as Hsw. rewrite E2 in Hsw.
destruct(Hsw ltac:(intros E;rewrite E in Eb0;rewrite(bdt(SOME(@Error a) =SOME Error)eq_refl)in Eb0;discriminate))
as[perm3 E3]. rewrite set_permute_set_permute, (wser_locals_perm _ _ Hw Hl1)in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
autorewrite with wdp tgo_db.
rewrite Egv,Ebd,Efc,Efc'. bd_simp. rewrite Ec0.
change(call_env args1 ss(set_permute perm3(dec_clock st)))with(set_permute perm3 stt). rewrite E3.
change(call_env args1 ss(tgo cc l((compile_oracle st)) (dec_clock st)))with(tgo cc l((compile_oracle st))stt).
rewrite F1,Ebf. cbn beta iota zeta. rewrite Eb0. split; [reflexivity|exact Hs]. }
 
pose proof(evaluate_eqn(Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl)st)as EE.
cbn[evaluate_body]in EE. rewrite Egv,Ebd,Efc in EE. cbn beta iota zeta in EE.
match type of EE with _= (if ?b then _ else _) =>destruct b eqn:Ech end; [ni_err st|]. clear EE.
destruct(cut_envs names(locals st))as[envs|]eqn:Ecut; [|ni_err st].
destruct(clock st=? 0)eqn:Ec0; [ni_err st|].
set(stt:=call_env args1 ss(push_env envs hdl(dec_clock st))).
destruct(ce_facts args1 ss envs hdl(dec_clock st))as(Hc_code&Hc_comp&Hc_or&Hc_gc&Hc_clk&Hc_td&Hc_loc).
fold stt in Hc_code,Hc_comp,Hc_or,Hc_gc,Hc_clk,Hc_td,Hc_loc.
cbn[code compile compile_oracle gc_fun clock termdep dec_clock set_clock]in Hc_code,Hc_comp,Hc_or,Hc_gc,Hc_clk,Hc_td.
assert(Hlt:eval_lt(prog',stt) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl,st))
by(unfold eval_lt;cbn[fst snd];rewrite Hc_clk,Hc_td;apply N.eqb_neq in Ec0;right;split; [reflexivity|left;lia]).
destruct(IH _ Hlt l cc ltac:(cbn[snd];rewrite Hc_code;exact Hcr)ltac:(cbn[snd];rewrite Hc_code;exact Hdom)
ltac:(cbn[snd];rewrite Hc_comp;exact Hcomp)ltac:(cbn[snd];rewrite Hc_gc;exact Hgc)ltac:(ni_tac))as[perm1 H1].
cbn[fst snd]in H1. rewrite Hc_or in H1.
destruct(Hsnd(set_permute perm1 stt)
ltac:(cbn[locals set_permute];rewrite Hc_loc;apply domain_fromList2_even)
ltac:(cbn[gc_fun set_permute];rewrite Hc_gc;exact Hgc))as[perm2 H2].
rewrite set_permute_set_permute in H2.
assert(Hsrc:forall P,call_env args1 ss(push_env envs hdl(set_permute(perm_cons(permute st 0)P) (dec_clock st)))
=set_permute P stt)
by(intros P;rewrite(push_env_perm_cons' envs hdl(dec_clock st)P(permute st 0)eq_refl),
call_env_set_permute;reflexivity).
destruct(evaluate(prog,set_permute perm2 stt))as[r0 s1]eqn:E2.
destruct(bool_decide(r0=SOME Error))eqn:Eb0.
{ apply bool_decide_spec in Eb0. subst r0. exists(perm_cons(permute st 0)perm2).
cs_go st stt Hsrc E2 E2. ni_fin. }
destruct(evaluate(prog',set_permute perm1 stt))as[r c1]eqn:E1.
destruct H2 as(<- &Hw&Hloc).
rewrite Eb0 in H1.
destruct(evaluate(prog',tgo cc l((compile_oracle st))stt))as[r1 t1]eqn:F1. destruct H1 as[->Hs].
assert(Hr0:r0<>SOME Error)
by(intros E;rewrite E in Eb0;apply Bool.not_true_iff_false in Eb0;apply Eb0,bool_decide_spec;reflexivity).
assert(Hsw:forall pp,locals s1=locals c1 ->
exists perm4,evaluate(prog,set_permute perm4 stt) = (r0,set_permute pp c1)).
{ intros pp Hl. pose proof(permute_swap_lemma prog(set_permute perm2 stt)pp)as Hp. rewrite E2 in Hp.
destruct(Hp Hr0)as[perm4 E4]. exists perm4. rewrite set_permute_set_permute in E4. rewrite E4.
rewrite<- (wser_locals_perm _ _ Hw Hl). reflexivity. }
destruct(evaluate_clock _ _ _ _ E1)as[Hck1 Htd1]. cbn[clock termdep set_permute]in Hck1,Htd1.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1&_&_&_&Hcp1&_). cbn[gc_fun compile set_permute]in Hg1,Hcp1.
assert(HcC1:code c1=code st).
{ rewrite<- Hc_code. symmetry. eapply(no_install_evaluate_const_code prog' (set_permute perm1 stt)_ c1).
split; [exact E1|split; [exact(proj1 Hnp)|]]. cbn[code set_permute]. rewrite Hc_code. exact(proj1(proj2(proj2 Hni))). }
destruct r0 as[[x ys|x y|kk0|kk0| | |ff|]|].
+  
destruct(pop_env c1)as[q|]eqn:Ep.
2: { destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. cs_loop;ni_fin. }
assert(Hq:clock q=clock c1/\ termdep q=termdep c1/\ code q=code c1/\ gc_fun q=gc_fun c1/\
compile_oracle q=compile_oracle c1)
by(pose proof(pop_env_const _ _ Ep);pose proof(pop_env_code_gc_fun_clock _ _ Ep);tauto).
destruct Hq as(Hqc&Hqt&Hqcd&Hqg&Hqo).
assert(Hcq:compile q=compile c1)by(unfold pop_env in Ep;destruct(stack c1)as[|[? ? ? [[? ?]|]] ?];try discriminate;injection Ep as<-;reflexivity).
assert(Hlt3:eval_lt(rh,set_vars rn ys q) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args hdl,st)).
{ unfold eval_lt,set_vars;cbn[fst snd clock termdep set_locals]. rewrite Hqc,Hqt,Htd1,Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right;split; [reflexivity|left;lia]. }
destruct Hs as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt3(code t1)cc ltac:(cbn[snd code set_vars set_locals];rewrite Hqcd;exact Hr1)
ltac:(cbn[snd code set_vars set_locals];rewrite Hqcd;exact Hd1)
ltac:(cbn[snd compile set_vars set_locals];rewrite Hcq, <- Hcp1,Hc_comp;exact Hcomp)
ltac:(cbn[snd gc_fun set_vars set_locals];rewrite Hqg, <- Hg1,Hc_gc;exact Hgc)ltac:(ni_tac))as[perm3 H3].
cbn[fst snd]in H3. change(compile_oracle(set_vars rn ys q))with(compile_oracle q)in H3. rewrite Hqo in H3.
destruct(Hsw perm3 Hloc)as[perm4 E4].
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all:try(ni_fin;fail).
all:exact H3.
+  
destruct hdl as[[n0[h[l3 l4]]]|].
2: { destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs]. }
assert(Hlt3:eval_lt(h,set_var n0 y c1) (Call(SOME(rn, (names, (rh, (l1,l2)))))dest args(SOME(n0, (h, (l3,l4)))),st)).
{ unfold eval_lt,set_var;cbn[fst snd clock termdep set_locals]. rewrite Htd1,Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right;split; [reflexivity|left;lia]. }
destruct Hs as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt3(code t1)cc ltac:(cbn[snd code set_var set_locals];exact Hr1)
ltac:(cbn[snd code set_var set_locals];exact Hd1)
ltac:(cbn[snd compile set_var set_locals];rewrite<- Hcp1,Hc_comp;exact Hcomp)
ltac:(cbn[snd gc_fun set_var set_locals];rewrite<- Hg1,Hc_gc;exact Hgc)ltac:(ni_tac))as[perm3 H3].
cbn[fst snd]in H3. change(compile_oracle(set_var n0 y c1))with(compile_oracle c1)in H3.
destruct(Hsw perm3 Hloc)as[perm4 E4].
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all:try(ni_fin;fail).
all:exact H3.
+  
exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct(Hsw(permute c1)Hloc)as[perm4 E4]. rewrite rm_perm in E4.
exists(perm_cons(permute st 0)perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
exfalso;apply Hr0;reflexivity.
+  
exists(perm_cons(permute st 0)perm2). cs_go st stt Hsrc E2 F1. ni_fin.
 
- destruct(IH(p1,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
destruct(evaluate(p1,set_permute perm1 st))as[r1 s1]eqn:E1.
destruct(bool_decide(r1=SOME Error))eqn:Eb1.
{ exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)). cbn[evaluate_body]. rewrite fix_clock_evaluate,E1.
apply bool_decide_spec in Eb1. subst r1. cbn. exact Logic.I. }
destruct(evaluate(p1,tgo cc l((compile_oracle st))st))as[r1' t1]eqn:F1. destruct H1 as[->Hs1].
destruct(bool_decide(r1=NONE))eqn:En.
+apply bool_decide_spec in En. subst r1.
destruct(evaluate_clock _ _ _ _ E1)as[Hck Htd]. cbn[clock termdep set_permute]in Hck,Htd.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1&_&_&_&Hc1&_). cbn[gc_fun compile set_permute]in Hg1,Hc1.
assert(HcS1:code s1=code st).
{ symmetry. apply(no_install_evaluate_const_code p1(set_permute perm1 st)NONE s1).
split; [exact E1|split; [|exact(proj1(proj2(proj2 Hni)))]].
destruct Hni as(Hi&_). unfold no_install in*. cbn[not_created_subprogs]in Hi. tauto. }
assert(Hlt:eval_lt(p2,s1) (Seq p1 p2,st)).
{ unfold eval_lt;cbn[fst snd psize]. right. split; [exact Htd|].
destruct(N.lt_ge_cases(clock s1) (clock st)); [left;exact H|right;split;lia]. }
destruct Hs1 as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt(code t1)cc Hr1 Hd1 ltac:(cbn[snd];rewrite<- Hc1;exact Hcomp)ltac:(cbn[snd];rewrite<- Hg1;exact Hgc)ltac:(ni_tac))
as[perm2 H2]. cbn[fst snd]in H2.
pose proof(permute_swap_lemma p1(set_permute perm1 st)perm2)as Hsw. rewrite E1 in Hsw.
destruct(Hsw ltac:(discriminate))as[perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite !fix_clock_evaluate,E3,F1. rewrite(bdt(@NONE(result a) =NONE)eq_refl).
rewrite<- Ht1 in H2. exact H2.
+exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite !fix_clock_evaluate,E1,F1,En. rewrite Eb1. split; [reflexivity|exact Hs1].
 
- destruct(get_var n st)as[x|]eqn:Ex;
[|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_get_var,Ex;ni_fin].
destruct(get_var_imm r st)as[y|]eqn:Ey;
[|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_get_var,tgo_get_var_imm,Ex,Ey;ni_fin].
destruct(word_cmp c0 x y)as[[]|]eqn:Ew;
[| |exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_get_var,tgo_get_var_imm,Ex,Ey,Ew;ni_fin].
+destruct(IH(p1,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite tgo_get_var,tgo_get_var_imm,sp_get_var,sp_get_var_imm,Ex,Ey,Ew. exact H.
+destruct(IH(p2,st)ltac:(unfold eval_lt;cbn;lia)l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm H]. cbn[fst snd]in H.
exists perm. rewrite(evaluate_eqn _(set_permute perm st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite tgo_get_var,tgo_get_var_imm,sp_get_var,sp_get_var_imm,Ex,Ey,Ew. exact H.
 
- destruct(cut_state(s,LN)st)as[stt|]eqn:Ecs;
[|exists(permute st);rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st));
cbn[evaluate_body];rewrite tgo_cut_state,Ecs;ni_fin].
destruct(cut_state_const _ _ _ Ecs)as[env ->].
assert(Hlt1:eval_lt(p,set_locals env st) (Loop s p s0,st))by(unfold eval_lt;cbn;lia).
destruct(IH _ Hlt1 l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac))as[perm1 H1]. cbn[fst snd]in H1.
change(compile_oracle(set_locals env st))with(compile_oracle st)in H1.
destruct(evaluate(p,set_permute perm1(set_locals env st)))as[r1 s1]eqn:E1.
assert(Hrun:forall perm,cut_state(s,LN) (set_permute perm st) =SOME(set_permute perm(set_locals env st)))
by(intros perm;rewrite sp_cut_state,Ecs;reflexivity).
destruct(bool_decide(r1=SOME Error))eqn:Eb1.
{ apply bool_decide_spec in Eb1. subst r1. exists perm1.
rewrite(evaluate_eqn _(set_permute perm1 st)). cbn[evaluate_body]. rewrite Hrun,fix_clock_evaluate,E1.
cbn[cont_loop]. destruct(bool_decide(SOME Error=SOME(Break 0)))eqn:Ebb;cbn beta iota zeta.
- apply bool_decide_spec in Ebb. discriminate.
- cbn[exit_loop]. rewrite(bdt(@SOME(result a)Error=SOME Error)eq_refl). exact Logic.I. }
destruct(evaluate(p,tgo cc l((compile_oracle st)) (set_locals env st)))as[r1' t1]eqn:F1.
destruct H1 as[->Hs1].
assert(Htrun:cut_state(s,LN) (tgo cc l((compile_oracle st))st) =
SOME(tgo cc l((compile_oracle st)) (set_locals env st)))
by(rewrite tgo_cut_state,Ecs;reflexivity).
destruct(cont_loop r1)eqn:Ecl.
+destruct(clock s1=? 0)eqn:Ec0.
*exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl.
assert(Hck:clock t1=clock s1)by(rewrite(nrel_code _ _ _ Hs1);reflexivity).
rewrite Hck,Ec0. cbn beta iota zeta.
destruct(bool_decide(SOME TimeOut=SOME Error)); [exact Logic.I|].
split; [reflexivity|]. apply nrel_flush,Hs1.
*destruct(evaluate_clock _ _ _ _ E1)as[Hck Htd]. cbn[clock termdep set_permute set_locals]in Hck,Htd.
destruct(evaluate_consts _ _ _ _ E1)as(Hg1&_&_&_&Hc1&_).
cbn[gc_fun compile set_permute set_locals]in Hg1,Hc1.
assert(HcS1:code s1=code st).
{ symmetry. apply(no_install_evaluate_const_code p(set_permute perm1(set_locals env st))r1 s1).
split; [exact E1|split; [|exact(proj1(proj2(proj2 Hni)))]].
destruct Hni as(Hi&_). unfold no_install in*. cbn[not_created_subprogs]in Hi. tauto. }
assert(Hlt2:eval_lt(Loop s p s0,dec_clock s1) (Loop s p s0,st)).
{ unfold eval_lt,dec_clock;cbn[fst snd clock termdep set_clock]. apply N.eqb_neq in Ec0. right;split; [exact Htd|left;lia]. }
destruct Hs1 as(Hr1&Hd1&Ht1).
destruct(IH _ Hlt2(code t1)cc Hr1 Hd1 ltac:(cbn[snd dec_clock compile set_clock];rewrite<- Hc1;exact Hcomp)
ltac:(cbn[snd dec_clock gc_fun set_clock];rewrite<- Hg1;exact Hgc)ltac:(ni_tac))as[perm2 H2].
cbn[fst snd]in H2.
pose proof(permute_swap_lemma p(set_permute perm1(set_locals env st))perm2)as Hsw. rewrite E1 in Hsw.
destruct(Hsw ltac:(intros ->;discriminate))as[perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite(evaluate_eqn _(set_permute perm3 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E3,F1,Ecl.
assert(Hck1:clock t1=clock s1)by(rewrite Ht1;reflexivity).
change(clock(set_permute perm2 s1))with(clock s1). rewrite Hck1,Ec0. unfold STOP.
change(dec_clock(set_permute perm2 s1))with(set_permute perm2(dec_clock s1)).
rewrite Ht1,tgo_dec_clock. exact H2.
+destruct(bool_decide(r1=SOME(Break 0)))eqn:Ebr.
*exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl,Ebr.
rewrite(nrel_code _ _ _ Hs1). rewrite tgo_cut_state.
destruct(cut_state(s0,LN)s1)as[s2|]eqn:Ecs2;cbn[OPTION_MAP].
-- destruct(cut_state_const _ _ _ Ecs2)as[env2 ->]. cbn beta iota zeta.
destruct(bool_decide(@NONE(result a) =SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite<- tgo_set_locals, <- (nrel_code _ _ _ Hs1). apply nrel_set_locals,Hs1.
-- cbn beta iota zeta. destruct(bool_decide(SOME(@Error a) =SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite<- (nrel_code _ _ _ Hs1). exact Hs1.
*exists perm1. rewrite(evaluate_eqn _(set_permute perm1 st)), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
rewrite Hrun,Htrun, !fix_clock_evaluate,E1,F1,Ecl,Ebr. cbn beta iota zeta.
destruct(bool_decide(exit_loop r1=SOME Error)); [exact Logic.I|]. split; [reflexivity|exact Hs1].
 
- exists(permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _(tgo _ _ _ st)). cbn[evaluate_body].
cbn[code tgo set_compile set_compile_oracle set_code]. rewrite<- Hdom,tgo_set_var.
destruct(classical_dec _);ni_fin.
 
- exfalso. destruct Hni as(Hi&_). unfold no_install in Hi. cbn[not_created_subprogs]in Hi. exact(Hi eq_refl).
Qed.

Lemma tgo_self l(s:state) :tgo(compile s)l(compile_oracle s)s=set_code l s.
Proof. destruct s;reflexivity. Qed.

 
Theorem no_install_no_alloc_compile_single_correct:forall(prog:prog a) (st:state)l,
code_rel(code st)l/\ no_install prog/\ no_alloc prog/\
no_install_code(code st) /\ no_alloc_code(code st) /\
domain(code st) =domain l/\ gc_fun_const_ok(gc_fun st) ->
exists perm',
let '(res,rst) :=evaluate(prog,set_permute perm' st)in
if bool_decide(res=SOME Error)then True else
let '(res1,rst1) :=evaluate(prog,set_code l st)in
res1=res/\ code_rel(code rst) (code rst1) /\ domain(code rst) =domain(code rst1) /\
rst1=set_code(code rst1)rst.
Proof.
intros prog st l(Hcr&Hi&Ha&Hic&Hac&Hd&Hg).
destruct(ni_main(prog,st)l(compile st)Hcr Hd eq_refl Hg(conj Hi(conj Ha(conj Hic Hac))))as[perm H].
exists perm. cbn[fst snd]in H. rewrite tgo_self in H.
destruct(evaluate(prog,set_permute perm st))as[res rst]eqn:E.
destruct(bool_decide(res=SOME Error)); [exact Logic.I|].
destruct(evaluate(prog,set_code l st))as[res1 rst1]. destruct H as(-> &H1&H2&H3).
split; [reflexivity|split; [exact H1|split; [exact H2|]]].
destruct(evaluate_consts _ _ _ _ E)as(_&_&_&_&Hc&_). cbn[compile set_permute]in Hc.
rewrite Hc,tgo_self in H3. exact H3.
Qed.

 
Theorem panLang_compile_word_to_word_thm:forall(st:state)l start,
code_rel(code st)l/\ no_install_code(code st) /\ no_alloc_code(code st) /\ no_mt_code(code st) /\
domain(code st) =domain l/\ gc_fun_const_ok(gc_fun st) ->
exists perm' (clk:N),
let prog:=Call NONE(SOME start) [0]NONE in
let '(res,rst) :=evaluate(prog,set_permute perm' st)in
if bool_decide(res=SOME Error)then True else
let '(res1,rst1) :=evaluate(prog,set_code l st)in
res1=res/\ clock rst1=clock rst/\ ffi rst1=ffi rst/\ stack_max rst1=stack_max rst.
Proof.
intros st l start(Hcr&Hic&Hac&_&Hd&Hg).
assert(Hi:no_install(@Call a NONE(SOME start) [0]NONE))
by(unfold no_install;cbn[not_created_subprogs];repeat split;discriminate).
assert(Ha:no_alloc(@Call a NONE(SOME start) [0]NONE))
by(unfold no_alloc;cbn[not_created_subprogs];repeat split;discriminate).
destruct(no_install_no_alloc_compile_single_correct(Call NONE(SOME start) [0]NONE)st l
(conj Hcr(conj Hi(conj Ha(conj Hic(conj Hac(conj Hd Hg)))))))as[perm H].
exists perm,0. cbv zeta.
destruct(evaluate(Call NONE(SOME start) [0]NONE,set_permute perm st))as[res rst].
destruct(bool_decide(res=SOME Error)); [exact Logic.I|].
destruct(evaluate(Call NONE(SOME start) [0]NONE,set_code l st))as[res1 rst1].
destruct H as(-> &_&_&H3). rewrite H3. split; [reflexivity|]. repeat split.
Qed.

End Correct.
End QdrK.

Module QdrL.
 
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import list_to_set.
Import lastn.
Import option pair.
Import combin.
Import words byte.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import mlstring.
Import ffi.
Import asm.
Import reg_alloc.
Import backend_common stackLang wordLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
Import wordSem wordConvs.
Import consts consts_with clock dec_clock code permute_swap stack_swap.
Import word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof.
Open Scope N_scope.

Import word_to_wordProof.
Import Qdql Qdr3 QdrJ QdrK.
Section Meter.
Context {c F:Type}.
Lemma Yln3 n p q k: @Yln1 64 c F n p q ->
@Yln1 64 c F n(Qdr2.wticks k p)(Qdr2.wticks k q).
Proof.
intros M;induction k;[exact M|]. intros st Local G.
destruct(clock st=? 0)eqn:Z.
- exists(permute st);rewrite rm_perm.
cbn[Qdr2.wticks];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z.
cbn beta iota zeta;rewrite bool_decide_eq_false_2 by discriminate.
rewrite bool_decide_eq_false_2 by discriminate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn beta iota zeta.
repeat split;auto;try apply word_state_eq_rel_refl.
- destruct(IHk(dec_clock st)Local G)as[pr R];exists pr.
assert(Step:forall(s:wordSem.state 64 c F)b,(clock s=?0)=false ->
evaluate(Seq Tick b,s)=evaluate(b,dec_clock s)).
{ intros s b E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite E;reflexivity. }
cbn[Qdr2.wticks]. rewrite !Step by exact Z. exact R.
Qed.
End Meter.

Lemma Yln4(l:list(N*(N*prog 64))):charges(fromAList l)(fromAList(List.map wmeter l)).
Proof.
unfold charges;intro i;rewrite !lookup_fromAList.
induction l as[|[j[n p]]l IH];[reflexivity|].
cbn[List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma domains u v:charges u v ->domain u=domain v.
Proof.
intros M;apply set_ext;intro i;rewrite !domain_lookup,M.
destruct(lookup i u)as[[n p]|];cbn;split;intros[? E];try discriminate;eauto.
Qed.
Lemma Yln5 {c F} u v x y:charges u x ->charges v y ->
word_to_wordProof.code_rel u v ->no_install_code y ->no_alloc_code y ->
@QdrK.code_rel 64 c F x y.
Proof.
intros U V R I A i n p E. rewrite U in E.
destruct(lookup i u)as[[j b]|]eqn:B;try discriminate;injection E as<- <-.
destruct(R i _ B)as(col&t&k&alg&cfg&K).
set(q:=SND(SND(compile_single t k alg cfg((i,(j,b)),col)))).
change(lookup i v=Some(j,q))in K.
assert(H:lookup i y=Some(j,Qdr2.wticks(bill i)q))by(rewrite V,K;reflexivity).
eexists;split;[exact H|]. split;[|split;[eapply I|eapply A];exact H].
apply Yln3. intros st L G. exact(csl_cor t k alg cfg i col b j q st eq_refl L G).
Qed.
End QdrL.

Module QdrM.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import list_to_set.
Import lastn.
Import option pair.
Import combin.
Import words byte.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import mlstring.
Import ffi.
Import asm.
Import reg_alloc.
Import backend_common stackLang wordLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
Import wordSem wordConvs.
Import consts consts_with clock dec_clock code permute_swap stack_swap.
Import word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof.
Open Scope N_scope.
Import word_to_wordProof.

Import FrontendWords.
Open Scope N_scope.
Lemma Yln6 start:
no_alloc(@wordLang.Call 64 None(Some start) [0]None) /\
no_install(@wordLang.Call 64 None(Some start) [0]None).
Proof. unfold no_alloc,no_install;cbn[not_created_subprogs];repeat split;discriminate. Qed.
Import Qa4O QdrL Qdr4 Qdr3 QdrJ.
Theorem optimized_word_run {c F} wconf co col optimized(s:wordSem.state 64 c F)start k r u:
word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->
no_install_code(fromAList(List.map wmeter optimized)) ->no_alloc_code(fromAList(List.map wmeter optimized)) ->
wordSem.code s=fromAList Ylms ->wordSem.stack s=[] ->gc_fun_const_ok(gc_fun s) ->
let p:=@wordLang.Call 64 None(Some start) [0]None in
evaluate(p,set_clock k s)=(r,u) ->r<>Some Error ->
exists v,evaluate(p,set_clock k(set_code(fromAList(List.map wmeter optimized))s))=(r,v) /\
clock v=clock u/\ ffi v=ffi u/\ stack_max v=stack_max u.
Proof.
intros compiled IT AT source empty gc p run ok.
assert(Hi:no_install_code(fromAList Ylms))by(rewrite<-Ylmt;apply loop_to_wordProof.loop_compile_no_install_code).
assert(Ha:no_alloc_code(fromAList Ylms))by(rewrite<-Ylmt;apply loop_to_wordProof.loop_compile_no_alloc_code).
assert(Hm:no_mt_code(fromAList Ylms))by(rewrite<-Ylmt;apply loop_to_wordProof.loop_compile_no_mt_code).
assert(HU:no_mt_code(fromAList FrontendWords.words))by(rewrite<-words_eq;apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof(no_mt_code_rel_ext _ _(conj HU(code_rel_ext_word_to_word _ _ _ _ _ compiled)))as U.
pose proof(@Yln5 c F _ _ _ _(Yln4 FrontendWords.words) (Yln4 optimized)U IT AT)as R.
assert(dom:domain(fromAList Ylms)=domain(fromAList(List.map wmeter optimized))).
{ unfold Ylms;rewrite<-(domains _ _(Yln4 FrontendWords.words)),<-(domains _ _(Yln4 optimized)).
exact(Yaku _ _ _ _ _ compiled). }
destruct(QdrK.panLang_compile_word_to_word_thm(set_clock k s) (fromAList(List.map wmeter optimized))start)as(perm&ignored&H).
{ cbn[code set_clock gc_fun];rewrite source;repeat(split; [assumption|]);exact gc. }
cbv zeta in H;fold p in H.
pose proof(permute_swap_lemma3 p(set_clock k s)perm)as swap;rewrite run in swap.
destruct swap as(perm' &stack' &permuted&_).
{ split; [exact ok|]. cbn[code set_clock wordSem.stack];rewrite empty,source.
repeat split;try assumption;first[apply(proj1(Yln6 start))|apply(proj2(Yln6 start))]. }
rewrite permuted in H. destruct(bool_decide(r=Some Error))eqn:err; [apply bool_decide_spec in err;contradiction|].
change(set_clock k(set_code(fromAList(List.map wmeter optimized))s))with(set_code(fromAList(List.map wmeter optimized)) (set_clock k s)).
destruct(evaluate(p,set_code(fromAList(List.map wmeter optimized)) (set_clock k s)))as[r' v]eqn:target.
destruct H as(-> &clocks&trace&depth). exists v;auto.
Qed.
End QdrM.

Module QdrN.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.



Import Qdql Qdr3 Qdqx.
Definition stack_result:= (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions:EVERY(fun '(n,(m,prg)) =>wordConvs.flat_exp_conventions prg&&
wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)measured_words.
Proof. vm_compute;reflexivity. Qed.
End QdrN.

Module QdrO.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qa4l.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.






Import Qa4p QdrJ QdrN Qdqx Qdr3 QdrC QdrG QdrD.
Lemma Yln7:
code.no_install_code(fromAList measured_words) /\ code.no_alloc_code(fromAList measured_words).
Proof.
destruct Yalb as[I A].
split;intros i k p H;rewrite(loaded i)in H;
destruct(sptree.lookup i(fromAList WordPipeline.optimized))as[[j q]|]eqn:E;try discriminate;
injection H as<- <-.
- specialize(I i j q E);induction(Qdql.bill i);[exact I|].
unfold wordConvs.no_install in*;cbn[wticks Qdr2.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
- specialize(A i j q E);induction(Qdql.bill i);[exact A|].
unfold wordConvs.no_alloc in*;cbn[wticks Qdr2.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
Qed.
Lemma raw_stack_length {c F} co(s:stackSem.state 64 c F) :
LENGTH(stackSem.stack(Qdr2.guest_raw_input co s))=LENGTH(stackSem.stack s).
Proof. reflexivity. Qed.
Lemma installed_safe_for_space input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms)k r u:
let w:=compiled_word_start input ms in
let call:=wordLang.Call None(Some bvl_to_bvi.InitGlobals_location) [0]None in
wordSem.evaluate(call,wordSem.set_clock k w)=(r,u) ->
r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->
wordSem.word_lang_safe_for_space w bvl_to_bvi.InitGlobals_location.
Proof.
intros w call E NE NT ck res t HE.
assert(good:res<>Some wordSem.Error).
{ intros ->;apply NE;eapply Yalc;[exact E|exact NT|exact HE|discriminate]. }
pose proof(word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location[0] (wordSem.set_clock ck w)res t(fromAList measured_words)
(conj HE(conj good(sptree.subspt_refl(fromAList measured_words)))))as HM.
destruct Yln7 as[NI NA].
pose proof(Yald w _ ck _ _ HE NI NA)as C.
change(is_true(backendProps.option_le(wordSem.stack_max t)
(OPTION_MAP2 MAX(Some 1) (OPTION_MAP2 N.add(Some 1)
(word_depth.max_depth(wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location(fromAList measured_words)))))))in HM.
assert(frames:wordSem.state_stack_size w=word_to_stack.stack_frame_size(fst(snd Stack.stackResult))).
{ unfold w,compiled_word_start;eapply pan_to_targetProof.initial_stack_frames;[exact stack_result_eq|reflexivity]. }
rewrite frames,Yln0,Maximum.maximum_eq in HM.
change(is_true(backendProps.option_le(wordSem.stack_max t) (Some 539)))in HM.
destruct(Yale _ HM)as(m&Em&Bm).
exists m;split;[exact Em|]. rewrite C.
change(m<=LENGTH(stackSem.stack(Qdr2.guest_raw_input stack_oracle(allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2(proj2(installed_limits input ms R))).
change(m<=2097104). clear -Bm;lia.
Qed.
End QdrO.

Module QdrP.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.

Import stack_rawcallProof.
Import Qdqw.

 
Section StackRawcall.
Context {a:N}.
Definition comp_seq(p1 p2:prog a) (i:spt N) (default:prog a) :prog a:=
match dest_case p1 p2 with
|Some(k,dest) =>
match lookup dest i with
|None=>default
|Some l=>
if l=? k then RawCall dest else
if l<? k then Seq(StackFree(k - l)) (RawCall dest)else
Seq(StackAlloc(l - k)) (RawCall dest)
end
|_=>default
end.

 
Fixpoint comp(i:spt N) (p:prog a) :prog a:=
match p with
|Seq p1 p2=>comp_seq p1 p2 i(Seq(comp i p1) (comp i p2))
|If c r ri p1 p2=>If c r ri(comp i p1) (comp i p2)
|Loop p1=>Loop(comp i p1)
|Call(Some(p1, (lr, (l1,l2))))dest None=>
Call(Some(comp i p1, (lr, (l1,l2))))dest None
|Call(Some(p1, (lr, (l1,l2))))dest(Some(p2, (k1,k2))) =>
Call(Some(comp i p1, (lr, (l1,l2))))dest(Some(comp i p2, (k1,k2)))
|_=>p
end.

 
Definition comp_top(i:spt N) (p:prog a) :prog a:=
match p with Seq p1 p2=>Seq(comp i p1) (comp i p2) |_=>comp i p end.

 
Definition compile(prog0:list(N*prog a)) :list(N*prog a) :=
let i:=collect_info prog0 LN in
MAP(fun '(n,b) => (n,comp_top i b))prog0.



 
Ltac syn_cases IH:=
match goal with b:prog _|- _=>destruct b end;cbn[comp];
try match goal with
|o:option(prog _*_) ,o0:option(prog _*_) |- _=>
destruct o as[[p1[lr[l1 l2]]]|]; [destruct o0 as[[p2[k1 k2]]|]|]
end;
try match goal with
| |- context[comp_seq ?b1 ?b2 ?i _] =>
unfold comp_seq;
let Ed:=fresh "Ed" in
destruct(dest_case b1 b2)as[[k dest]|]eqn:Ed;
[apply dest_case_SOME in Ed;destruct Ed as[-> ->];
destruct(lookup dest i)as[l|];
[destruct(l=? k); [|destruct(l<? k)] | ]
| ]
end;
cbn[comp].

Ltac rw_ih IH:=repeat(rewrite IH by(cbn[psz];lia)).

Ltac top_cases aux:=
unfold comp_top;match goal with p:prog _|- _=>destruct p end;
rewrite ?aux;try reflexivity.

Lemma get_labels_comp_aux(i:spt N) :forall e:prog a,get_labels(comp i e) =get_labels e.
Proof.
intros e;induction e as[e IH]using psz_ind.
syn_cases IH;cbn[get_labels];rw_ih IH;rewrite ?(proj1 UNION_EMPTY), ?(proj2 UNION_EMPTY);reflexivity.
Qed.

 
Theorem get_labels_comp:forall i(e:prog a),
get_labels(comp i e) =get_labels e/\ get_labels(comp_top i e) =get_labels e.
Proof.
intros i e;split; [apply get_labels_comp_aux|].
top_cases(get_labels_comp_aux i). cbn[get_labels];rewrite !get_labels_comp_aux;reflexivity.
Qed.

Theorem MAP_FST_compile:forall(code0:list(N*prog a)),MAP FST(compile code0) =MAP FST code0.
Proof.
intros code0;unfold compile;generalize(collect_info code0 LN)as i;intros i.
induction code0 as[|[n p]l IH];cbn; [reflexivity|]. rewrite IH;reflexivity.
Qed.

Theorem domain_fromAList_compile:forall(code0:list(N*prog a)),
domain(fromAList(compile code0)) =domain(fromAList code0).
Proof.
intros code0;rewrite !sptree.domain_fromAList.
change(MAP fst(compile code0))with(MAP FST(compile code0)).
rewrite MAP_FST_compile;reflexivity.
Qed.

End StackRawcall.
Section Defs.
Context {a:N} {c ffi_t:Type}.

Definition state_rel(i:spt N) (s t:state a c ffi_t) :Prop:=
exists c0,
domain c0=domain(code s) /\
t=set_code c0 s/\
state_ok i(code s) /\
forall n b,lookup n(code s) =SOME b ->
exists i,state_ok i(code s) /\ lookup n c0=SOME(comp_top i b).
Implicit Types s t:state a c ffi_t.
Lemma state_rel_inv i s t:
state_rel i s t ->exists c0,t=set_code c0 s/\ state_rel i s(set_code c0 s).
Proof. intros H;pose proof H as(c0&_& -> &_);exists c0;split; [reflexivity|exact H]. Qed.

Lemma state_rel_same_code i s s1 c0:
state_rel i s(set_code c0 s) ->code s1=code s ->state_rel i s1(set_code c0 s1).
Proof.
intros(c1&D&E&O&L)Ec.
assert(c1=c0)as ->by(apply(f_equal code)in E;exact(eq_sym E)).
exists c0;rewrite Ec;repeat split;auto.
Qed.

Lemma simple_comp i(p:prog a) :simple p=true ->comp i p=p/\ comp_top i p=p.
Proof. destruct p;intros H;try discriminate H;split;reflexivity. Qed.

Lemma state_rel_reindex i i' s t:state_rel i s t ->state_ok i' (code s) ->state_rel i' s t.
Proof. intros(c1&D&E&O&L)O';exists c1;repeat split;auto. Qed.
Lemma find_code_rel i s cd dest(regs0:fmap N(word_loc a))b:
state_rel i s(set_code cd s) ->find_code dest regs0(code s) =SOME b ->
exists i',state_ok i' (code s) /\ find_code dest regs0 cd=SOME(comp_top i' b).
Proof.
intros(c1&D&Ec1&O&L)H. apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct dest as[l|r];cbn[find_code]in H|- *.
- exact(L _ _ H).
- destruct(FLOOKUP regs0 r)as[[w|l n]|];try discriminate H.
destruct(n=? 0); [exact(L _ _ H)|discriminate H].
Qed.

End Defs.
End QdrP.

Module QdrQ.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition facts:=num_map(option(word 64)).
Definition read(a:facts)r:=match lookup r a with Some v=>v|None=>None end.
Definition agrees a s:=forall r w,read a r=Some w ->wordSem.get_var r s=Some(Word w).
Definition update(a:facts)r(v:option(word 64)):=insert r v a.
Lemma Yln8 a s r(x:word_loc 64)v:agrees a s ->(forall w,v=Some w ->x=Word w) ->
agrees(update a r v)(wordSem.set_var r x s).
Proof.
intros A V i w H;unfold read,update in H;rewrite lookup_insert in H.
change(lookup i(insert r x(wordSem.locals s))=Some(Word w)).
rewrite lookup_insert;destruct(decide(i=r));[rewrite(V _ H);reflexivity|exact(A i w H)].
Qed.
Fixpoint moves(a:facts)(ms:list(N*N)):facts:=
match ms with nil=>a|(dst,src)::rest=>update(moves a rest)dst(read a src)end.
Lemma Yln9 a s ms vs:agrees a s ->wordSem.get_vars(MAP SND ms)s=Some vs ->
agrees(moves a ms)(wordSem.set_vars(MAP FST ms)vs s).
Proof.
intros A;revert vs;induction ms as[|[d r]ms IH];intros vs G.
- injection G as<-;exact A.
- cbn[MAP SND wordSem.get_vars]in G.
destruct(wordSem.get_var r s)as[x|]eqn:X;[|discriminate].
destruct(wordSem.get_vars _ s)as[ys|]eqn:Y;[|discriminate].
injection G as<-;cbn[moves];apply(Yln8 _(wordSem.set_vars(MAP FST ms)ys s)d x).
+exact(IH _ eq_refl).
+intros w E;rewrite(A _ _ E)in X;congruence.
Qed.
End Count.
End QdrQ.

Module QdrR.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma unknown s:agrees LN s.
Proof. intros r w H;unfold read in H;rewrite lookup_LN in H;discriminate. Qed.
Definition effect(a:facts) (i:asm.inst 64):facts:=
match i with
|asm.Const r w=>update a r(Some w)
|Arith(Binop op d r(Imm w))=>update a d(match read a r with Some x=>wordLang.word_op op[x;w]|_=>None end)
|Arith(Binop _ d _ _)|Arith(asm.Shift _ d _ _)|Mem asm.Load d _|Mem asm.Load8 d _=>update a d None
|Mem asm.Store _ _=>a
|_=>LN end.
Lemma effect_sound a i s u:agrees a s ->wordSem.inst i s=Some u ->agrees(effect a i)u.
Proof.
intros A E;destruct i as[|r w|z|op r[b w]|];try apply unknown.
- injection E as<-;apply Yln8;[assumption|congruence].
- destruct z as[op d r ri|sh d r ri| | | | | |];try apply unknown.
+destruct ri as[j|w]. all:cbn[effect];cbn[wordSem.inst]in E;unfold wordSem.assign in E;
destruct(wordSem.word_exp _ _)eqn:U;[injection E as<-|discriminate];apply Yln8;try assumption;try congruence.
intros y Y;destruct(read a r)as[x|]eqn:R;[|discriminate].
cbn[wordSem.word_exp MAP]in U;rewrite(A _ _ R)in U.
cbn[wordSem.the_words]in U;rewrite Y in U;inversion U;reflexivity.
+cbn[wordSem.inst]in E;unfold wordSem.assign in E.
destruct(wordSem.word_exp _ _);[injection E as<-|discriminate].
cbn[effect];apply Yln8;[exact A|congruence].
- destruct op;try apply unknown.
all:cbn[wordSem.inst]in E;destruct(wordSem.word_exp _ _)as[[v|]|];try discriminate.
+destruct(wordSem.mem_load _ _);[injection E as<-|discriminate].
cbn[effect];apply Yln8;[exact A|congruence].
+destruct(wordSem.mem_load_byte_aux _ _ _ _);[injection E as<-|discriminate].
cbn[effect];apply Yln8;[exact A|congruence].
+destruct(wordSem.get_var _ _)as[stored|];try discriminate.
unfold wordSem.mem_store in E;destruct(classical_dec _);try discriminate.
injection E as<-;exact A.
Qed.
End Count.
End QdrR.

Module QdrS.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ QdrR.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition out:=option(wordSem.result 64).
Fixpoint follow(a:facts)p:option(out*facts):=
match p with
|wordLang.Seq b c=>match follow a b with Some(None,m)=>follow m c|z=>z end
|wordLang.Move _ l=>Some(None,moves a l)
|wordLang.Inst i=>Some(None,effect a i)
|wordLang.Tick=>Some(None,a)
|wordLang.Get d _|wordLang.OpCurrHeap _ d _=>Some(None,update a d None)
|wordLang.Continue n=>Some(Some(wordSem.Continue n),a)
|wordLang.Break n=>Some(Some(wordSem.Break n),a)
|wordLang.If cmp j(Reg k)b c=>
match read a j,read a k with
|Some v,Some w=>match wordSem.word_cmp cmp(Word v)(Word w)with
|Some true=>follow a b|Some false=>follow a c|None=>None end
|_,_=>None end
|_=>None end.
Lemma follows p a s r m t u:follow a p=Some(r,m) ->agrees a s ->
wordSem.evaluate(p,s)=(t,u) ->t<>Some wordSem.Error ->t<>Some wordSem.TimeOut ->t=r/\ agrees m u.
Proof.
revert a s r m t u;induction p using wordConvs.prog_nested_ind;
intros fa st rr mm res0 uu Check A E NE NT;cbn[follow]in Check;try discriminate Check.
all:try solve[rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E;
injection Check as<- <-;injection E as<- <-;auto].
all:try(injection Check as<- <-;rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E).
all:try solve[destruct(wordSem.clock st=?0);injection E as<- <-;[contradiction|split;[reflexivity|exact A]]].
all:try solve[destruct(wordSem.inst _ _)eqn:I;injection E as<- <-;[split;[reflexivity|eapply effect_sound;eassumption]|contradiction]].
all:try solve[destruct(ALL_DISTINCT _)eqn:D;[destruct(wordSem.get_vars _ _)eqn:G|];injection E as<- <-;try contradiction;split;[reflexivity|eapply Yln9;eassumption]].
all:try solve[lazymatch type of E with context[match ?o with Some _=>_|None=>_ end]=>destruct o end;injection E as<- <-;try contradiction;split;[reflexivity|apply Yln8;[assumption|congruence]]].
- rewrite wev_seq in E.
destruct(follow fa p1)as[[[v|]b]|]eqn:L;try discriminate Check;
destruct(wordSem.evaluate(p1,st))as[res1 st1]eqn:B;
assert(G:res1<>Some wordSem.Error/\ res1<>Some wordSem.TimeOut)by
(split;intros ->;cbn in E;injection E as<- _;contradiction);
destruct(IHp1 _ _ _ _ _ _ L A B(proj1 G)(proj2 G))as[->P].
+cbn in E;injection E as<- <-;injection Check as<- <-;auto.
+rewrite bool_decide_eq_true_2 in E by reflexivity;eapply IHp2;eassumption.
- destruct ri as[k|];[|discriminate Check].
lazymatch type of Check with context[match read fa ?j with _=>_ end]=>destruct(read fa j)eqn:X end;[|discriminate Check].
destruct(read fa k)eqn:Y;[|discriminate Check].
rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body wordSem.get_var_imm]in E.
rewrite(A _ _ X),(A _ _ Y)in E.
destruct(wordSem.word_cmp _ _ _)as[[]|]eqn:D;[eapply IHp1|eapply IHp2|discriminate Check];eassumption.
Qed.
End Count.
End QdrS.

Module QdrT.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ QdrR QdrS.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Variable reg:N.
Definition knows a i:=match read a reg with Some w=>w2n w=?i|_=>false end.
Definition at_round(i:N):facts:=update LN reg(Some(n2w i)).
Definition counter i s:=wordSem.get_var reg s=Some(Word(n2w i)).
Lemma counter_known a i s:agrees a s ->knows a i=true ->counter i s.
Proof.
intros A K;unfold knows in K;destruct(read a reg)as[w|]eqn:R;[|discriminate].
apply N.eqb_eq in K;subst i;unfold counter;rewrite n2w_w2n;apply A;exact R.
Qed.
Lemma known_counter i s:counter i s ->agrees(at_round i)s.
Proof.
intros C j w R;unfold at_round,update,read in R;rewrite lookup_insert in R.
destruct(decide(j=reg))as[->|N];[injection R as<-;exact C|rewrite lookup_LN in R;discriminate].
Qed.
Lemma cut_counter i s x(names:num_map unit):
lookup reg names<>None ->counter i s ->wordSem.cut_state(names,LN)s=Some x ->counter i x.
Proof.
intros L H E;unfold wordSem.cut_state,wordSem.cut_env,wordSem.cut_envs,wordSem.cut_names in E.
cbn[FST SND]in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;[|discriminate]end.
injection E as<-;unfold counter,wordSem.get_var in*;change(lookup reg(union(inter(wordSem.locals s)(@LN unit))(inter(wordSem.locals s)names))=Some(Word(n2w i))).
rewrite lookup_union,!lookup_inter,H,lookup_LN;destruct(lookup reg names);congruence.
Qed.
Variables step limit:N.
Definition advances i p:bool:=
match follow(at_round(step*i))p with
|Some(Some(wordSem.Continue 0),m)=> (i<?limit)&&knows m(step*(i+1))
|Some(Some(wordSem.Break 0),_)=>i=?limit
|_=>false end.
Definition ready names p:=match lookup reg(names:num_map unit)with
|Some _=>List.forallb(fun i=>advances(N.of_nat i)p) (List.seq O(Datatypes.S(N.to_nat limit)))
|None=>false end.
Lemma counted_iteration names p i s x r u:
ready names p=true ->i<=limit ->counter(step*i)s ->
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->
(r=Some(wordSem.Continue 0) /\ i<limit/\ counter(step*(i+1))u) \/ (r=Some(wordSem.Break 0) /\ i=limit).
Proof.
intros R I C X E NE NT.
unfold ready in R;destruct(lookup reg names)eqn:L;[|discriminate].
pose proof(known_counter _ _(cut_counter(step*i)s x names ltac:(congruence)C X))as A.
rewrite List.forallb_forall in R;specialize(R(N.to_nat i)ltac:(apply List.in_seq;lia)).
rewrite N2Nat.id in R;unfold advances in R.
destruct(follow _ _)as[[[v|]m]|]eqn:T;try discriminate.
destruct(follows _ _ _ _ _ _ _ T A E NE NT)as[->U].
destruct v as[| |[|bn]|[|cn]| | | |];try discriminate.
- right;apply N.eqb_eq in R;auto.
- left;apply Bool.andb_true_iff in R as[B H];apply N.ltb_lt in B;exact(conj eq_refl(conj B(counter_known _ _ _ U H))).
Qed.
End Count.
End QdrT.

Module QdrU.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma unknown s:agrees LN s.
Proof. intros r w H;unfold read in H;rewrite lookup_LN in H;discriminate. Qed.
Definition effect(a:facts) (i:asm.inst 64):facts:=
match i with
|asm.Const r w=>update a r(Some w)
|Arith(Binop op d r(Imm w))=>update a d(match read a r with Some x=>wordLang.word_op op[x;w]|_=>None end)
|Arith(Binop _ d _ _)|Arith(asm.Shift _ d _ _)|Mem asm.Load d _=>update a d None
|_=>LN end.
Lemma effect_sound a i s u:agrees a s ->wordSem.inst i s=Some u ->agrees(effect a i)u.
Proof.
intros A E;destruct i as[|r w|z|op r[b w]|];try apply unknown.
- injection E as<-;apply Yln8;[assumption|congruence].
- destruct z as[op d r ri|sh d r ri| | | | | |];try apply unknown.
+destruct ri as[j|w]. all:cbn[effect];cbn[wordSem.inst]in E;unfold wordSem.assign in E;
destruct(wordSem.word_exp _ _)eqn:U;[injection E as<-|discriminate];apply Yln8;try assumption;try congruence.
intros y Y;destruct(read a r)as[x|]eqn:R;[|discriminate].
cbn[wordSem.word_exp MAP]in U;rewrite(A _ _ R)in U.
cbn[wordSem.the_words]in U;rewrite Y in U;inversion U;reflexivity.
+cbn[wordSem.inst]in E;unfold wordSem.assign in E.
destruct(wordSem.word_exp _ _);[injection E as<-|discriminate].
cbn[effect];apply Yln8;[exact A|congruence].
- destruct op;try apply unknown.
cbn[wordSem.inst]in E;destruct(wordSem.word_exp _ _)as[[v|]|];try discriminate.
destruct(wordSem.mem_load _ _);[injection E as<-|discriminate].
cbn[effect];apply Yln8;[exact A|congruence].
Qed.
End Count.
End QdrU.

Module QdrV.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ QdrU.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition out:=option(wordSem.result 64).
Fixpoint follow(a:facts)p:option(out*facts):=
match p with
|wordLang.Seq b c=>match follow a b with Some(None,m)=>follow m c|z=>z end
|wordLang.Move _ l=>Some(None,moves a l)
|wordLang.Inst i=>Some(None,effect a i)
|wordLang.Tick=>Some(None,a)
|wordLang.Get d _|wordLang.OpCurrHeap _ d _=>Some(None,update a d None)
|wordLang.Continue n=>Some(Some(wordSem.Continue n),a)
|wordLang.Break n=>Some(Some(wordSem.Break n),a)
|wordLang.If cmp j(Reg k)b c=>
match read a j,read a k with
|Some v,Some w=>match wordSem.word_cmp cmp(Word v)(Word w)with
|Some true=>follow a b|Some false=>follow a c|None=>None end
|_,_=>None end
|_=>None end.
Lemma follows p a s r m t u:follow a p=Some(r,m) ->agrees a s ->
wordSem.evaluate(p,s)=(t,u) ->t<>Some wordSem.Error ->t<>Some wordSem.TimeOut ->t=r/\ agrees m u.
Proof.
revert a s r m t u;induction p using wordConvs.prog_nested_ind;
intros fa st rr mm res0 uu Check A E NE NT;cbn[follow]in Check;try discriminate Check.
all:try solve[rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E;
injection Check as<- <-;injection E as<- <-;auto].
all:try(injection Check as<- <-;rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E).
all:try solve[destruct(wordSem.clock st=?0);injection E as<- <-;[contradiction|split;[reflexivity|exact A]]].
all:try solve[destruct(wordSem.inst _ _)eqn:I;injection E as<- <-;[split;[reflexivity|eapply effect_sound;eassumption]|contradiction]].
all:try solve[destruct(ALL_DISTINCT _)eqn:D;[destruct(wordSem.get_vars _ _)eqn:G|];injection E as<- <-;try contradiction;split;[reflexivity|eapply Yln9;eassumption]].
all:try solve[lazymatch type of E with context[match ?o with Some _=>_|None=>_ end]=>destruct o end;injection E as<- <-;try contradiction;split;[reflexivity|apply Yln8;[assumption|congruence]]].
- rewrite wev_seq in E.
destruct(follow fa p1)as[[[v|]b]|]eqn:L;try discriminate Check;
destruct(wordSem.evaluate(p1,st))as[res1 st1]eqn:B;
assert(G:res1<>Some wordSem.Error/\ res1<>Some wordSem.TimeOut)by
(split;intros ->;cbn in E;injection E as<- _;contradiction);
destruct(IHp1 _ _ _ _ _ _ L A B(proj1 G)(proj2 G))as[->P].
+cbn in E;injection E as<- <-;injection Check as<- <-;auto.
+rewrite bool_decide_eq_true_2 in E by reflexivity;eapply IHp2;eassumption.
- destruct ri as[k|];[|discriminate Check].
lazymatch type of Check with context[match read fa ?j with _=>_ end]=>destruct(read fa j)eqn:X end;[|discriminate Check].
destruct(read fa k)eqn:Y;[|discriminate Check].
rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body wordSem.get_var_imm]in E.
rewrite(A _ _ X),(A _ _ Y)in E.
destruct(wordSem.word_cmp _ _ _)as[[]|]eqn:D;[eapply IHp1|eapply IHp2|discriminate Check];eassumption.
Qed.
End Count.
End QdrV.

Module QdrW.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ QdrU QdrV.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition knows a i:=match read a 2 with Some w=>w2n w=?i|_=>false end.
Definition at_round(i:N):facts:=update LN 2(Some(n2w i)).
Definition advances i p:bool:=
match follow(at_round i)p with
|Some(Some(wordSem.Continue 0),m)=> (i<?24)&&knows m(i+1)
|Some(Some(wordSem.Break 0),_)=>i=?24
|_=>false end.
Definition ready names p:=match lookup 2(names:num_map unit)with
|Some _=>List.forallb(fun i=>advances(N.of_nat i)p) (List.seq O 25)
|None=>false end.
Fixpoint counted a p:bool:=match p with
|wordLang.Seq b c=>match b with
|wordLang.Loop names body _=>knows a 0&&ready names body
|_=>match follow a b with Some(None,m)=>counted m c|_=>false end end
|_=>false end.
End Count.

Definition permutation:=match List.find(fun e=>fst e=?156)WordPipeline.optimized with
|Some(_,(_,p))=>p|_=>wordLang.Skip end.
Lemma rounds_checked:counted LN permutation=true.
Proof. vm_compute;reflexivity. Qed.
End QdrW.

Module QdrX.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.

 
Definition C:N:=192.
Definition rates3:Type:=(N*N*N)%type.
Definition charge(z:rates3) (r e:N) :=
N.max(snd z) (N.max(fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Definition levy(i:N):N:=
if i=?104 then 1 else
if i=?117 then 1 else
if i=?119 then 1 else
if i=?147 then 1 else
if i=?151 then 25 else
if i=?154 then 41 else
if i=?197 then 1 else
if i=?206 then 7 else
if i=?207 then 1 else
if i=?211 then 1 else
if i=?224 then 1 else
if i=?437 then 1 else
if i=?475 then 1 else
if i=?601 then 1 else
if i=?627 then 1 else
if i=?645 then 8 else
if i=?646 then 4 else
if i=?661 then 14 else
if i=?709 then 1 else
if i=?711 then 1 else
if i=?719 then 1 else
if i=?725 then 1 else
if i=?727 then 3 else
if i=?731 then 1 else
if i=?844 then 1 else
if i=?845 then 2 else 0.
Definition inner a:=if(a=?68)||(a=?72)then 4 else a.
Section Segments.
Variable loop_charge:N.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee(p:wordLang.prog a)(ret raise cont br post:N):N:=
match p with
|wordLang.Seq l r=>fee l ret raise cont br(fee r ret raise cont br post)
|wordLang.If _ _ _ l r=>N.max(fee l ret raise cont br post)(fee r ret raise cont br post)
|wordLang.Loop _ b _=>loop_charge+fee b ret raise 0 post 0
|wordLang.Call None d _ _=>charge(extra d)ret raise
|wordLang.Call(Some(_,(_, (q,_))))d _ h=>charge(extra d) (fee q ret raise cont br post) (match h with None=>raise|Some(_, (t,_))=>fee t ret raise cont br post end)
|wordLang.Tick=>post-1
|wordLang.Raise _=>raise+2
|wordLang.ShareInst _ _ _=>post+2
|wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret
|_=>post end.

Fixpoint checked(p:wordLang.prog a)(r e c b k:N):bool:=
match p with
|wordLang.Seq x y=>checked x r e c b(fee y r e c b k)&&checked y r e c b k
|wordLang.If _ _ _ x y=>checked x r e c b k&&checked y r e c b k
|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v+inner loop_charge-1 in
(fee x r e l k l<=?v)&&checked x r e l k l
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>checked q r e c b k&&match h with None=>true|Some(_, (t,_))=>checked t r e c b k end
|_=>true end.
Fixpoint supported(p:wordLang.prog a) :bool:=
match p with
|wordLang.Break n|wordLang.Continue n=>n=?0
|wordLang.Call _ None _ _=>false
|wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l&&supported r
|wordLang.Loop _ b _=>supported b
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q&&match h with None=>true|Some(_, (t,_))=>supported t end
|wordLang.Call None _ _ None=>true
|_=>match Yal8 p with Some _=>true|None=>false end end.
End Segments.

Import Qdr3.

Definition local(i:N):=if i=?156 then 1150 else if(i=?157)||(i=?834)then(if i=?157 then 72 else 68)else if(i<? 64) || (i=? 90) || (i=? 91)then 0 else 2.
Definition pair {a} x i(p:wordLang.prog a):=let f:=fee(local i)x p in let k:=2*levy i in(f(C+k)0 0 0 0,f 0(C+k)0 0 0,k+f 0 0 0 0 0).
Definition improve(a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a(fst t) (snd(snd t))))Qdr3.measured_words)in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Fixpoint rates(n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) |Datatypes.S k=>improve(rates k)end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a(fst t) (snd(snd t))))Qdr3.measured_words).
Definition premium(d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Import QdrQ QdrR QdrS QdrT.
Definition after(a:facts)p:=match follow a p with Some(None,m)=>m|_=>LN end.
Definition YlnA(charge:N) (a:facts)n q r e k step bound:=
let v:=fee charge premium q r e 0 k 0 in
knows 14 a 0&&ready 14 step bound n q&&
(4*(bound+1)<=?charge) && (fee charge premium q r e v k v<=?v) &&
checked charge premium q r e v k v.
Fixpoint special(charge:N) (a:facts)(p:wordLang.prog 64)r e c b k:bool:=
checked charge premium p r e c b k||
match p with
|wordLang.Seq x y=>special charge a x r e c b(fee charge premium y r e c b k) &&special charge(after a x)y r e c b k
|wordLang.If _ _ _ x y=>special charge a x r e c b k&&special charge a y r e c b k
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>special charge LN q r e c b k&&match h with None=>true|Some(_, (t,_))=>special charge LN t r e c b k end
|wordLang.Loop n q _=>YlnA charge a n q r e k 8 17||YlnA charge a n q r e k 1 8||YlnA charge a n q r e k 1 16
|_=>false end.
Import QdrW QdrV.
Definition YlnB(p:wordLang.prog 64):=match p with wordLang.Loop n q e=>Some(n,q,e)|_=>None end.
Fixpoint checked_path a(p:wordLang.prog 64)r e c b k:bool:=match p with
|wordLang.Seq x y=>let post:=fee 1150 premium y r e c b k in
match YlnB x with
|Some(n,q,_)=>let v:=fee 1150 premium q r e 0 post 0 in
knows a 0&&ready n q&& (fee 1150 premium q r e v post v<=?v) &&
checked 1150 premium q r e v post v&&checked 1150 premium y r e c b k
|None=>checked 1150 premium x r e c b post&&
match follow a x with Some(None,m)=>checked_path m y r e c b k|_=>false end end
|_=>false end.
Definition passes i p r e:=if i=?156 then checked_path LN p r e 0 0 0 else if(i=?157)||(i=?834)then special(local i)LN p r e 0 0 0 else checked(local i)premium p r e 0 0 0.
Definition word_ok(t:N*(N*wordLang.prog 64)):bool:=
let p:=snd(snd t)in supported p&& (bool_decide(pair premium(fst t)p=premium(Some(fst t)))) &&
passes(fst t)p(C+2*levy(fst t))0&&passes(fst t)p 0(C+2*levy(fst t)) &&passes(fst t)p 0 0.

Definition bad:=Eval vm_compute in List.map fst(List.filter(fun t=>negb(word_ok t))Qdr3.measured_words).
Print bad.
Lemma word_checked:List.forallb word_ok Qdr3.measured_words=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque final_table.
End QdrX.

Module QdrY.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.

Import Qdr3 QdrX.
Definition lcount(n:nat):=if(Nat.eqb n 36||Nat.eqb n 34)%bool then 2%nat else Nat.min 23 n.
Fixpoint mark(n:nat) (p:wordLang.prog 64):wordLang.prog 64:=
match p with
|wordLang.Seq x y=>wordLang.Seq(mark n x)(mark n y)
|wordLang.If c r i x y=>wordLang.If c r i(mark n x)(mark n y)
|wordLang.Loop a x b=>wordLang.Loop a(wticks(lcount n) (mark n x))b
|wordLang.Call(Some(v,(l,(q,lab))))d a h=>
wordLang.Call(Some(v,(l,(mark n q,lab))))d a
(match h with None=>None|Some(j,(t,ls))=>Some(j,(mark n t,ls))end)
|_=>p end.
Definition rounds(i:N):nat:=if i=?156 then 575%nat else if(i=?157)||(i=?834)then(if i=?157 then 36%nat else 34%nat)else if(i<? 64) || (i=? 90) || (i=? 91)then O else 1%nat.
Lemma YlnC i:local i=2*N.of_nat(rounds i).
Proof. unfold local,rounds;destruct(i=?156),((i=?157)||(i=?834)),(i=?157),((i<? 64) || (i=? 90) || (i=? 91));reflexivity. Qed.
Definition tag i p:=wticks(N.to_nat(levy i)) (mark(rounds i)p).
Definition stamped:=List.map(fun '(i,(k,p))=>(i,(k,tag i p)))measured_words.
Definition book:=fromAList stamped.
Lemma YlnD i k p:lookup i(fromAList measured_words)=Some(k,p) ->
lookup i book=Some(k,tag i p).
Proof.
unfold book,stamped;rewrite !lookup_fromAList;generalize measured_words.
induction l as[|[j[n q]]l IH];[discriminate|].
cbn[List.map ALOOKUP];destruct(decide(j=i))as[->|N];[intros[= -> ->];reflexivity|auto].
Qed.
End QdrY.

Module QdrZ.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import Qa3s Qa3w Qa3x.


Import Qa3y Qdql Qdqv Qdqx Qa3r.


Import QdrP QdrX QdrY.
Fixpoint inside(n:nat) (p:stackLang.prog 64):stackLang.prog 64:=
match p with
|Seq x y=>Seq(inside n x)(inside n y)
|If c r i x y=>If c r i(inside n x)(inside n y)
|Loop x=>Loop(ticks n(inside n x))
|Call(Some(x,lab))d h=>Call(Some(inside n x,lab))d(match h with None=>None|Some(y,k)=>Some(inside n y,k)end)
|_=>p end.
Definition deploy(t:N*stackLang.prog 64):=
let '(i,p):=t in(i,match p with
|Seq h b=>Seq h(ticks(N.to_nat(levy i)) (inside(lcount(rounds i))b))
|_=>p end).
Definition ds:=List.map deploy Qdqx.ds.
Definition raw:=QdrP.compile ds.
Definition allocated:=stack_alloc.compile(backend.data_conf baselineBackendConfig)raw.
Definition measured_removed:=stack_remove.compile false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location allocated.
Definition metered:=stack_names.compile YOm measured_removed.
Lemma raw_eq:QdrP.compile ds=raw.
Proof. reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile(backend.data_conf baselineBackendConfig)raw=allocated.
Proof. reflexivity. Qed.
Lemma removed_eq:stack_remove.compile false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof. reflexivity. Qed.
Lemma renamed_eq:stack_names.compile YOm measured_removed=metered.
Proof. reflexivity. Qed.
End QdrZ.

Module Qdra.
Import Qdql QdrZ.

Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. vm_cast_no_check(eq_refl(emitted StackNames.renamed)). Qed.
End Qdra.

Module Qdrb.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qdql QdrZ Qdra.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked:labels_ok measured_sections.
Proof. split;vm_compute;reflexivity. Qed.
Lemma guest_calling_convention:
EVERY(fun p=>call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute;reflexivity. Qed.
Lemma guest_entry_pc:loc_to_pc 0 0 measured_sections=Some 0.
Proof. vm_compute;reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F)co save regs0:
labSem.code s=measured_sections ->
ptr_reg s=10 ->len_reg s=11 ->ptr2_reg s=12 ->len2_reg s=13 ->link_reg s=1 ->
~failed s -> (forall i,FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in(cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save ->io_regs s n i k=None) ->
(forall k n,k IN save ->cc_regs s n k=None) ->
(forall x,x IN mem_domain s ->w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s ->w2n x MOD 8=0) ->
state_rel(make_init(fromAList metered)co regs0 save s)s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H;rewrite lookup_fromAList in H. split.
+rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map,Forall_forall in A. exact(A _(ALOOKUP_In _ _ _ H)).
+rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with|- _/\ _=>split end;try assumption;try(rewrite link,len;discriminate);try(rewrite link,ptr;discriminate);
try(rewrite link,len2;discriminate);try(rewrite link,ptr2;discriminate).
+intros i. destruct(co i)as[cfg[ps bs]]eqn:E. specialize(empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+rewrite cod;exact(proj1(labels_ok_imp _ guest_labels_checked)).
+unfold good_dimindex;vm_compute;auto.
Qed.
End Qdrb.

Module Qdrc.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import bit.
Import list rich_list.
Import list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import relation.
Import alist sptree.
Import string.
Import mlstring.
Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import evaluateProps.
Import asm asmSem asmProps.
Import labLang lab_filter lab_to_target.


Import targetSem targetProps.
Import labSem labProps.
Import semanticsProps.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.basic Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.bytes Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.inst Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_lemmas Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_syntax Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_invariants Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_nop Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_labels Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_compute Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.rl_remove Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.code_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.pos_props Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.shmem Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_setup Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_asm Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_jump Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_ffi Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_install Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.cc_share Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.compile_correct Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.sem_machine Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_defs Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.init_state_rel Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.filter_skip.
Import wordLang(word_loc,Word,Loc).
Import wordSem(mem_load_byte_aux,mem_store_byte_aux,write_bytearray,mem_load_32,
mem_store_32,buffer,position,buffer_buffer,space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import Qa3z Qa40.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import Qa1t.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import Qa41 Qa42 Qa1v Qa43 Qnh.
Import LabPrice Qa1m Qa1q Qa1u Qa1s Qa44.
Local Opaque YQp Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QcIb QcIg QcIj QcIm Qdr7 Qdrb Qdql QdrZ Qdra.
Definition guest_lab_start input ms:=
align_dm(align_sdm(make_init(machineConfig baselineSubmission) (sourceFfi input)bootstrapEndpoint
(packedWordMemory installedMemory)baselineDataDomain submissionSharedDomain ms measured_sections(lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w 3788(fun _=>(YQp,[])))).

Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite<- Sections.sections_eq. exact erased. Qed.


 
Theorem weighted_run_halts cost input ms ticks out u:Yhvy cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks(guest_lab_start input ms))=(Halt out,u) ->
Yhuz input ms(YHQ cost(labSem.set_clock ticks(guest_lab_start input ms))).
Proof.
intros checked R run.
set(mc:=machineConfig baselineSubmission).
pose proof(baseline_pan_installed ms R)as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as(ast&mem&ptr&dm&sdm&Hp&Hgis&Hshared&A2&A4&Ab&le&room&disj&B0&B1&B2&B3&B4&bits&names&meta).
destruct(meta baselineFirst baseline_mmio_min_index)as(map_ok&mmio&size).
destruct Yak4 as(_&F&Sh).
assert(pos:lab_to_target.pos YQp=LENGTH nativeCode).
{ pose proof(backendProof.compile_lab_LENGTH ac YaNs(filter_skip Sections.sections)nativeCode YQp Yak5)as P.
change(lab_to_target.pos YaNs)with 0 in P. rewrite N.add_0_r in P;exact P. }
assert(oracle:init_defs.compiler_oracle_ok(fun _=>(YQp,[])) (labels YQp) (LENGTH nativeCode)ac(targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact(conj eq_refl(conj pos F)). }
destruct(weighted_aligned_entry cost mc Sections.sections(fun _=>(YQp,[]))
YaNs YQp ac nativeCode ms 3788 bootstrapEndpoint(packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst(sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact Yak2|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact Yak5|];split;[exact F|];
split;[exact(baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact Yak3|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
measured_sections filtered_same ticks out u run)as(layout&labs&check&machine&tie&v&halt&trace&light).
match type of machine with state_rel(_,(_,(_,?pc))) ?s ?a _=>set(st:=s)in*;set(p:=pc)in*;set(aa:=a)in*end.
pose proof(Yhvv cost _ _(sr_code_similar(proj1(state_rel_iff _ _ _ _ _ _ _)machine))
(Yhvz cost layout labs checked check))as covered.
destruct(Yhw6 cost p layout labs _ covered(labSem.set_clock ticks st) (Halt out)v eq_refl halt
ltac:(discriminate)mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine))as(steps&ms' &B&done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qdrc.

Module Qdrd.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qdql QdrZ Qdra Qdrb Qdrc.
Local Opaque metered measured_sections.
Definition named_start input ms:=
stack_to_labProof.make_init(fromAList metered)stack_oracle(MAP(stack_names.find_name YOm) [2;3;4])Yak6(guest_lab_start input ms).
Lemma named_start_related input ms:stack_to_labProof.state_rel(named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed;try reflexivity;try discriminate.
- change(~(1 IN Yak6)). unfold Yak6;rewrite<-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
- intros x H. exact(@backendProof.byte_aligned_MOD 64(or_intror eq_refl)x(proj2 H)).
Qed.
Lemma named_entry_location input ms:loc_to_pc 0 0(labSem.code(guest_lab_start input ms))=Some(pc(guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End Qdrd.

Module Qdre.
Import Base.
Import alist sptree.
Import ZArith.
Import QcIG QcIH QcIJ QcIh QcIq QcIz QcIi QdrZ.
Open Scope Z_scope.

 
Definition guest_wdata:table_data:=mk_data[
(0%N,body(Some(-35245)) (Some 2876) (Some 2888),None);
(1%N,body None None(Some 4),None);
(2%N,body None None(Some 4),None);
(4%N,body(Some 8)None(Some 11),None);
(5%N,body None(Some 9)None,None);
(6%N,body(Some 16)None None,None);
(64%N,body(Some(-35425)) (Some 2696) (Some 2708),None);
(65%N,body(Some(-35618)) (Some 2503) (Some 2515),None);
(66%N,body None(Some 4) (Some 12),None);
(67%N,body(Some 24)None None,None);
(68%N,body(Some(-10)) (Some 19) (Some 27),None);
(69%N,body(Some 5)None None,None);
(70%N,body(Some 7)None None,None);
(71%N,body(Some(-17)) (Some 14) (Some 22),None);
(72%N,body(Some 5)None None,None);
(73%N,body(Some 7)None None,None);
(74%N,body(Some(-18)) (Some 14) (Some 22),None);
(75%N,body(Some 5)None None,None);
(76%N,body(Some 7)None None,None);
(77%N,body(Some(-111))None None,None);
(78%N,body(Some(-112))None None,None);
(79%N,body(Some(-23))None None,None);
(80%N,body(Some(-41))None None,None);
(81%N,body(Some 14)None None,None);
(82%N,body(Some 30)None None,None);
(83%N,body(Some 14)None None,None);
(84%N,body(Some(-1))None None,None);
(85%N,body(Some 8)None None,None);
(86%N,body(Some(-1))None None,None);
(87%N,body(Some 10)None(Some 17),None);
(88%N,body(Some(-1))None None,None);
(89%N,body(Some 3)None(Some 7),None);
(90%N,body(Some(-61)) (Some 3) (Some 11),None);
(91%N,body(Some(-32))None(Some(-12)),None);
(92%N,body(Some(-10))None None,None);
(93%N,body(Some(-10))None None,None);
(94%N,body(Some(-23)) (Some 10) (Some 17),None);
(95%N,body(Some(-15)) (Some 20) (Some 28),None);
(96%N,body(Some(-16)) (Some 20) (Some 28),None);
(97%N,body(Some(-42))None None,None);
(98%N,body(Some(-11)) (Some 24) (Some 33),None);
(99%N,body(Some(-9))None None,None);
(100%N,body(Some 1)None None,None);
(101%N,body(Some(-6))None None,None);
(102%N,body(Some(-44))None None,None);
(103%N,body(Some(-9))None None,None);
(104%N,body(Some(-29))None(Some 7),None);
(105%N,body(Some(-1))None None,Some(body(Some(-1))None None));
(106%N,body(Some(-19))None None,None);
(107%N,body(Some(-18))None None,None);
(108%N,body(Some(-19))None None,None);
(109%N,body(Some(-18))None None,None);
(110%N,body(Some(-5))None(Some 21),None);
(111%N,body(Some 5)None None,None);
(112%N,body(Some 5)None None,Some(body(Some 5)None None));
(113%N,body(Some 5)None None,Some(body(Some 5)None None));
(114%N,body(Some 5)None None,None);
(115%N,body(Some 2)None None,None);
(116%N,body(Some(-12))None None,Some(body(Some(-12))None None));
(117%N,body(Some(-99))None None,Some(body(Some(-99))None None));
(118%N,body(Some 35)None None,Some(body(Some 35)None None));
(119%N,body(Some(-17))None None,None);
(120%N,body(Some(-31))None(Some 7),None);
(121%N,body(Some(-79))None(Some 7),None);
(122%N,body(Some(-67))None None,None);
(123%N,body(Some(-41))None None,None);
(124%N,body(Some 49)None None,None);
(125%N,body(Some 18)None None,Some(body(Some 18)None None));
(126%N,body(Some(-39))None None,None);
(127%N,body(Some(-37))None(Some 10),None);
(128%N,body(Some(-32))None(Some 86),Some(body(Some(-35))None(Some 83)));
(129%N,body(Some 21) (Some(-19)) (Some 111),None);
(130%N,body(Some 16) (Some(-22)) (Some 109),None);
(131%N,body(Some 31) (Some(-9)) (Some 122),Some(body(Some 28) (Some(-12)) (Some 119)));
(132%N,body(Some 15)None None,None);
(133%N,body(Some 85) (Some 34) (Some 164),None);
(134%N,body(Some 99) (Some 47) (Some 178),None);
(135%N,body(Some 20) (Some(-20)) (Some 125),None);
(136%N,body(Some 8) (Some(-32)) (Some 104),None);
(137%N,body(Some(-111))None None,Some(body(Some(-111))None None));
(138%N,body(Some(-111))None(Some 7),None);
(139%N,body(Some(-102))None(Some 18),None);
(140%N,body(Some(-110))None(Some 42),None);
(141%N,body(Some(-1))None None,None);
(142%N,body(Some(-1))None None,None);
(143%N,body(Some(-6))None(Some 7),None);
(144%N,body(Some 0)None(Some 11),None);
(145%N,body(Some(-3))None(Some 7),None);
(146%N,body(Some(-14))None(Some 7),Some(body(Some(-17))None(Some(-14))));
(147%N,body(Some(-4))None(Some 7),None);
(148%N,body(Some(-130))None(Some 34),None);
(149%N,body(Some 0) (Some 29) (Some 39),None);
(150%N,body(Some 45)None None,None);
(151%N,body(Some 18)None(Some 7),None);
(152%N,body(Some(-36))None(Some 7),None);
(153%N,body(Some(-199))None(Some 47),None);
(154%N,body(Some(-13))None(Some 7),None);
(155%N,body(Some 184) (Some 29) (Some 39),None);
(156%N,body(Some(-15942))None(Some 7),None);
(157%N,body(Some(-16014))None(Some 7),None);
(158%N,body(Some(-16345))None(Some 24),None);
(159%N,body None(Some 0)None,None);
(160%N,body(Some(-89)) (Some(-20)) (Some 7),None);
(161%N,body(Some(-20)) (Some 7) (Some 8),None);
(162%N,body(Some(-32)) (Some 18) (Some 20),None);
(163%N,body(Some(-20)) (Some 7) (Some 8),None);
(164%N,body(Some(-32)) (Some(-6)) (Some 7),None);
(165%N,body(Some(-6)) (Some 19) (Some 29),None);
(166%N,body(Some(-31)) (Some 18) (Some 20),None);
(167%N,body(Some(-35)) (Some 7) (Some 7),None);
(168%N,body(Some(-2)) (Some(-59)) (Some 7),None);
(169%N,body(Some(-76)) (Some 18) (Some 20),None);
(170%N,body(Some(-106)) (Some 5) (Some 7),None);
(171%N,body(Some(-88)) (Some(-22)) (Some 7),None);
(172%N,body(Some(-44))None None,None);
(173%N,body(Some(-44))None None,None);
(174%N,body(Some(-2))None(Some 7),None);
(175%N,body(Some(-3))None(Some 7),None);
(176%N,body(Some(-12))None(Some 7),None);
(177%N,body(Some(-2))None(Some 7),None);
(178%N,body(Some(-11))None(Some(-2)),None);
(179%N,body(Some(-31))None(Some 7),None);
(180%N,body(Some(-14))None(Some(-4)),None);
(181%N,body(Some(-3))None(Some 7),None);
(182%N,body(Some 1) (Some 34) (Some 42),None);
(183%N,body(Some(-31)) (Some 29) (Some 37),None);
(184%N,body(Some(-44))None None,None);
(185%N,body(Some(-41))None None,None);
(186%N,body(Some(-38))None(Some 15),None);
(187%N,body(Some(-39))None(Some 15),None);
(188%N,body(Some 3) (Some 26) (Some 33),None);
(189%N,body(Some(-61)) (Some 40) (Some 47),None);
(190%N,body(Some 28) (Some 40) (Some 46),None);
(191%N,body(Some(-286)) (Some 43) (Some 50),None);
(192%N,body(Some(-49)) (Some 18) (Some 25),None);
(193%N,body(Some(-33))None(Some 19),None);
(194%N,body(Some(-34))None(Some 11),None);
(195%N,body(Some 2)None None,None);
(196%N,body(Some 2)None None,None);
(197%N,body(Some(-55))None None,None);
(198%N,body(Some(-32)) (Some 41) (Some 48),None);
(199%N,body(Some(-408)) (Some 36) (Some 45),None);
(200%N,body(Some(-440)) (Some 31) (Some 40),None);
(201%N,body(Some 2)None None,None);
(202%N,body(Some(-35))None(Some 13),None);
(203%N,body(Some(-112))None(Some 21),None);
(204%N,body(Some(-35))None(Some 17),None);
(205%N,body(Some(-17))None(Some 26),Some(body(Some(-20))None(Some 23)));
(206%N,body(Some(-40))None(Some 7),None);
(207%N,body(Some 42)None(Some 58),None);
(208%N,body(Some(-18))None(Some 54),None);
(209%N,body(Some(-20))None(Some 52),None);
(210%N,body(Some(-26))None(Some 21),None);
(211%N,body(Some(-32))None(Some 7),None);
(212%N,body(Some(-96))None(Some 25),None);
(213%N,body(Some(-28))None(Some 19),None);
(214%N,body(Some(-19))None(Some 53),None);
(215%N,body(Some(-15)) (Some(-55)) (Some 81),None);
(216%N,body(Some 23) (Some(-17)) (Some 128),None);
(217%N,body(Some(-18)) (Some(-52)) (Some 81),None);
(218%N,body(Some(-15)) (Some(-49)) (Some 84),None);
(219%N,body(Some(-23))None(Some 24),None);
(220%N,body(Some 28)None None,None);
(221%N,body(Some 20)None None,None);
(222%N,body(Some(-50))None None,None);
(223%N,body(Some(-87))None(Some 7),None);
(224%N,body(Some(-68))None(Some 7),None);
(225%N,body(Some(-33))None(Some 92),None);
(226%N,body(Some(-82))None(Some 77),None);
(227%N,body(Some(-125)) (Some(-72)) (Some 103),None);
(228%N,body(Some(-32))None(Some 23),None);
(229%N,body(Some 53)None(Some 139),None);
(230%N,body(Some 12)None(Some 38),None);
(231%N,body(Some(-27)) (Some(-91)) (Some 65),None);
(232%N,body(Some(-16432)) (Some 38) (Some 47),None);
(233%N,body(Some(-13)) (Some 40) (Some 81),None);
(234%N,body(Some 2261) (Some 10) (Some 20),None);
(235%N,body(Some(-184)) (Some(-59)) (Some 18),None);
(236%N,body(Some(-84))None(Some 23),None);
(237%N,body(Some(-282)) (Some 38) (Some 48),None);
(238%N,body(Some(-354)) (Some 52) (Some 62),None);
(239%N,body(Some(-526)) (Some 63) (Some 69),None);
(240%N,body(Some(-422)) (Some 54) (Some 65),None);
(241%N,body(Some(-205)) (Some 37) (Some 45),None);
(242%N,body(Some(-216)) (Some 40) (Some 49),None);
(243%N,body(Some(-438)) (Some 62) (Some 70),None);
(244%N,body(Some(-208))None(Some 18),None);
(245%N,body None(Some 0)None,None);
(246%N,body(Some(-2))None(Some 6),None);
(247%N,body(Some 20)None(Some 23),None);
(248%N,body(Some 122) (Some 69) (Some 136),None);
(249%N,body(Some 61) (Some 429) (Some 435),None);
(250%N,body(Some(-3)) (Some(-59)) (Some 7),None);
(251%N,body(Some(-1)) (Some(-16)) (Some 7),None);
(252%N,body(Some(-56)) (Some 20) (Some 29),None);
(253%N,body(Some 268) (Some 110) (Some 115),None);
(254%N,body(Some(-227)) (Some 5) (Some 7),None);
(255%N,body(Some(-31)) (Some 2) (Some 22),None);
(256%N,body(Some 6) (Some 374) (Some 380),Some(body(Some 3) (Some 371) (Some 377)));
(257%N,body(Some(-987)) (Some 38) (Some 47),None);
(258%N,body(Some(-257)) (Some(-46)) (Some 31),None);
(259%N,body(Some(-4561)) (Some 40) (Some 49),None);
(260%N,body(Some(-1099)) (Some 55) (Some 64),None);
(261%N,body(Some(-791)) (Some 55) (Some 64),None);
(262%N,body(Some(-798)) (Some 55) (Some 64),None);
(263%N,body(Some(-896)) (Some 55) (Some 64),None);
(264%N,body(Some(-588)) (Some 55) (Some 64),None);
(265%N,body(Some(-365)) (Some 56) (Some 60),None);
(266%N,body(Some(-2188)) (Some 73) (Some 77),None);
(267%N,body(Some(-7359)) (Some 54) (Some 63),None);
(268%N,body(Some(-72))None(Some 19),None);
(269%N,body(Some(-70)) (Some 23) (Some 24),None);
(270%N,body(Some(-127)) (Some 38) (Some 38),None);
(271%N,body(Some(-98)) (Some 32) (Some 35),None);
(272%N,body(Some(-53)) (Some 23) (Some 24),None);
(273%N,body(Some(-30)) (Some 21) (Some 23),None);
(274%N,body(Some(-1814)) (Some 27) (Some 31),None);
(275%N,body(Some(-107)) (Some 48) (Some 57),None);
(276%N,body(Some(-263)) (Some 32) (Some 41),None);
(277%N,body(Some(-16581)) (Some 52) (Some 62),None);
(278%N,body(Some(-110)) (Some 11) (Some 20),None);
(279%N,body(Some(-36)) (Some(-72)) (Some 60),None);
(280%N,body(Some(-24)) (Some(-58)) (Some 75),None);
(281%N,body(Some 4) (Some(-46)) (Some 79),None);
(282%N,body(Some(-10)) (Some 37) (Some 44),None);
(283%N,body(Some(-16)) (Some 64) (Some 106),None);
(284%N,body(Some 0) (Some 10) (Some 20),None);
(285%N,body(Some(-33223)) (Some 26) (Some 72),None);
(286%N,body None(Some 0)None,None);
(287%N,body(Some(-32692)) (Some 29) (Some 39),None);
(288%N,body(Some(-92))None None,None);
(289%N,body(Some(-104)) (Some 25) (Some 29),None);
(290%N,body(Some(-57))None None,None);
(291%N,body(Some(-36))None(Some 19),None);
(292%N,body(Some(-208)) (Some 36) (Some 44),None);
(293%N,body(Some(-73)) (Some 7) (Some 15),None);
(294%N,body(Some(-37))None(Some 26),None);
(295%N,body(Some 12) (Some 33) (Some 41),None);
(296%N,body(Some 27) (Some 39) (Some 44),Some(body(Some 24) (Some 36) (Some 41)));
(297%N,body(Some 23) (Some 37) (Some 43),Some(body(Some 20) (Some 34) (Some 40)));
(298%N,body(Some(-108)) (Some 29) (Some 39),None);
(299%N,body(Some 11)None None,None);
(300%N,body(Some(-12)) (Some 45) (Some 44),None);
(301%N,body(Some(-32)) (Some 46) (Some 48),None);
(302%N,body(Some(-24)) (Some 43) (Some 36),None);
(303%N,body(Some(-17)) (Some 58) (Some 59),None);
(304%N,body(Some 13) (Some 85) (Some 86),None);
(305%N,body(Some(-14)) (Some 8) (Some 22),None);
(306%N,body(Some(-32)) (Some(-19)) (Some 7),Some(body(Some(-35)) (Some(-22)) (Some(-23))));
(307%N,body(Some(-116)) (Some(-103)) (Some 21),None);
(308%N,body(Some 7) (Some 35) (Some 42),Some(body(Some 4) (Some 32) (Some 39)));
(309%N,body(Some(-10)) (Some 20) (Some 34),None);
(310%N,body(Some(-106)) (Some 11) (Some 32),None);
(311%N,body(Some(-97)) (Some 37) (Some 57),None);
(312%N,body(Some(-38)) (Some 56) (Some 58),None);
(313%N,body(Some(-6)) (Some 42) (Some 43),None);
(314%N,body(Some(-72)) (Some 59) (Some 61),None);
(315%N,body(Some(-28)) (Some 76) (Some 58),None);
(316%N,body(Some(-51)) (Some(-39)) (Some 7),None);
(317%N,body(Some(-3)) (Some(-7)) (Some 7),None);
(318%N,body(Some(-68)) (Some(-17)) (Some 7),None);
(319%N,body(Some(-36)) (Some 12) (Some 33),None);
(320%N,body(Some(-147)) (Some 26) (Some 46),None);
(321%N,body(Some(-4)) (Some 33) (Some 40),None);
(322%N,body(Some(-63)) (Some(-3)) (Some 20),None);
(323%N,body(Some(-7))None None,None);
(324%N,body(Some(-33)) (Some 43) (Some 52),None);
(325%N,body(Some(-2)) (Some 15) (Some 24),None);
(326%N,body(Some(-61))None(Some(-23)),None);
(327%N,body(Some(-3)) (Some(-40)) (Some 7),None);
(328%N,body(Some(-3)) (Some(-10)) (Some 7),None);
(329%N,body(Some(-1)) (Some(-40)) (Some 7),None);
(330%N,body(Some(-3)) (Some 14) (Some 20),None);
(331%N,body(Some(-107)) (Some 4) (Some 11),None);
(332%N,body(Some(-113)) (Some 56) (Some 66),None);
(333%N,body(Some(-385)) (Some 56) (Some 59),None);
(334%N,body(Some 23)None(Some 66),None);
(335%N,body(Some(-70)) (Some 23) (Some 24),None);
(336%N,body(Some(-112)) (Some 33) (Some 35),None);
(337%N,body(Some(-123)) (Some 41) (Some 39),None);
(338%N,body(Some(-30)) (Some 21) (Some 23),None);
(339%N,body(Some(-53)) (Some 23) (Some 24),None);
(340%N,body(Some(-41)) (Some 21) (Some 23),None);
(341%N,body(Some(-30)) (Some 21) (Some 23),None);
(342%N,body(Some(-111)) (Some 29) (Some 33),None);
(343%N,body(Some(-116)) (Some 29) (Some 33),None);
(344%N,body(Some(-111)) (Some 29) (Some 33),None);
(345%N,body(Some(-1255)) (Some 11) (Some 21),None);
(346%N,body(Some(-1249)) (Some 23) (Some 32),None);
(347%N,body(Some 2)None None,None);
(348%N,body(Some 6)None None,None);
(349%N,body(Some 2)None None,None);
(350%N,body(Some 6)None None,None);
(351%N,body(Some 4)None None,None);
(352%N,body(Some 6)None None,None);
(353%N,body(Some 6)None None,None);
(354%N,body(Some(-7))None None,None);
(355%N,body(Some 2)None None,None);
(356%N,body(Some 3)None None,None);
(357%N,body(Some(-107)) (Some 48) (Some 57),None);
(358%N,body(Some(-102))None(Some 30),None);
(359%N,body(Some(-6))None(Some(-24)),None);
(360%N,body(Some(-35))None(Some 7),None);
(361%N,body(Some(-68))None(Some 23),None);
(362%N,body(Some(-33))None(Some 24),None);
(363%N,body(Some(-269))None(Some 47),None);
(364%N,body(Some(-35))None(Some 34),None);
(365%N,body(Some(-68)) (Some(-263)) (Some 50),None);
(366%N,body(Some(-43))None(Some 22),None);
(367%N,body(Some(-492)) (Some 5) (Some 36),None);
(368%N,body(Some(-501)) (Some(-4)) (Some 27),None);
(369%N,body(Some(-16334))None(Some 39),None);
(370%N,body(Some(-16804)) (Some 31) (Some 61),None);
(371%N,body(Some(-16812)) (Some 23) (Some 53),None);
(372%N,body(Some(-16812)) (Some 23) (Some 53),None);
(373%N,body(Some(-16812)) (Some 23) (Some 53),None);
(374%N,body(Some(-16812)) (Some 23) (Some 53),None);
(375%N,body(Some(-16812)) (Some 23) (Some 53),None);
(376%N,body(Some(-16812)) (Some 23) (Some 53),None);
(377%N,body(Some(-1)) (Some(-65)) (Some 7),None);
(378%N,body(Some(-273)) (Some(-23)) (Some 35),None);
(379%N,body(Some(-286)) (Some 42) (Some 53),None);
(380%N,body(Some(-16432)) (Some 38) (Some 47),None);
(381%N,body(Some(-16694)) (Some 60) (Some 71),None);
(382%N,body(Some(-16688)) (Some 66) (Some 75),None);
(383%N,body(Some(-42))None None,None);
(384%N,body(Some(-81))None(Some 21),None);
(385%N,body(Some(-237)) (Some(-78)) (Some 33),None);
(386%N,body(Some 94) (Some 119) (Some 129),None);
(387%N,body(Some 82) (Some 108) (Some 117),None);
(388%N,body(Some(-180)) (Some(-16)) (Some 29),None);
(389%N,body(Some(-38)) (Some(-37)) (Some 28),None);
(390%N,body(Some 5)None None,None);
(391%N,body(Some(-35)) (Some(-1)) (Some 7),None);
(392%N,body(Some(-198))None(Some 21),None);
(393%N,body(Some 26) (Some 43) (Some 46),None);
(394%N,body(Some 43) (Some 62) (Some 66),None);
(395%N,body(Some(-106)) (Some 32) (Some 41),None);
(396%N,body(Some(-35)) (Some 35) (Some 43),None);
(397%N,body(Some(-16430)) (Some 37) (Some 46),None);
(398%N,body(Some(-16432)) (Some 47) (Some 57),None);
(399%N,body(Some(-16431)) (Some 57) (Some 68),None);
(400%N,body(Some(-31)) (Some(-23)) (Some 34),None);
(401%N,body(Some(-16444)) (Some 67) (Some 80),None);
(402%N,body(Some(-17)) (Some(-72)) (Some 19),None);
(403%N,body(Some(-16450)) (Some 66) (Some 79),None);
(404%N,body(Some(-74)) (Some 36) (Some 44),None);
(405%N,body(Some(-46)) (Some 45) (Some 55),None);
(406%N,body(Some(-74)) (Some 36) (Some 44),None);
(407%N,body(Some(-46)) (Some 45) (Some 55),None);
(408%N,body(Some(-15)) (Some(-297)) (Some 21),None);
(409%N,body(Some(-36))None(Some 27),None);
(410%N,body(Some(-263)) (Some(-161)) (Some 34),None);
(411%N,body(Some(-27)) (Some(-48)) (Some 35),None);
(412%N,body(Some(-229))None(Some 32),None);
(413%N,body(Some(-76)) (Some 46) (Some 55),None);
(414%N,body(Some(-41)) (Some(-51)) (Some 33),None);
(415%N,body(Some(-46)) (Some 56) (Some 67),None);
(416%N,body(Some(-2))None(Some 7),None);
(417%N,body(Some(-76)) (Some 46) (Some 55),None);
(418%N,body(Some(-76)) (Some 46) (Some 55),None);
(419%N,body(Some(-166)) (Some 1) (Some 47),None);
(420%N,body(Some(-308)) (Some 52) (Some 61),None);
(421%N,body(Some(-30)) (Some(-115)) (Some 34),None);
(422%N,body(Some(-186)) (Some(-16)) (Some 46),None);
(423%N,body(Some(-175)) (Some 15) (Some 60),None);
(424%N,body(Some(-336)) (Some 27) (Some 46),None);
(425%N,body(Some(-35)) (Some 35) (Some 43),None);
(426%N,body(Some(-261)) (Some(-217)) (Some 36),None);
(427%N,body(Some(-720)) (Some 64) (Some 72),None);
(428%N,body(Some(-306)) (Some 59) (Some 71),None);
(429%N,body(Some(-303)) (Some 59) (Some 71),None);
(430%N,body(Some(-313)) (Some 55) (Some 67),None);
(431%N,body(Some(-16690)) (Some 35) (Some 43),None);
(432%N,body(Some(-35)) (Some(-56)) (Some 7),None);
(433%N,body(Some(-175)) (Some(-40)) (Some 25),None);
(434%N,body(Some(-10))None None,None);
(435%N,body(Some 7) (Some 34) (Some 42),None);
(436%N,body(Some(-9)) (Some 29) (Some 37),None);
(437%N,body(Some(-31)) (Some 8) (Some 15),None);
(438%N,body(Some 31) (Some 61) (Some 71),None);
(439%N,body(Some(-34)) (Some 25) (Some 33),None);
(440%N,body(Some(-25)) (Some(-22)) (Some 7),None);
(441%N,body(Some(-82)) (Some 41) (Some 50),None);
(442%N,body(Some(-72)) (Some 36) (Some 45),None);
(443%N,body(Some(-28)) (Some 46) (Some 49),None);
(444%N,body(Some(-78)) (Some 41) (Some 47),None);
(445%N,body(Some(-37)) (Some 40) (Some 47),None);
(446%N,body(Some(-27)) (Some 35) (Some 44),None);
(447%N,body(Some(-32)) (Some(-4)) (Some 33),None);
(448%N,body(Some(-24)) (Some 1) (Some 47),None);
(449%N,body(Some(-122)) (Some(-134)) (Some 36),None);
(450%N,body(Some(-221)) (Some(-226)) (Some 38),None);
(451%N,body(Some(-34))None(Some 7),None);
(452%N,body(Some(-28))None(Some 35),None);
(453%N,body(Some(-31))None(Some 34),None);
(454%N,body(Some(-71)) (Some(-128)) (Some 7),None);
(455%N,body(Some(-240)) (Some(-102)) (Some 18),None);
(456%N,body(Some(-17))None None,None);
(457%N,body(Some(-3)) (Some 30) (Some 34),None);
(458%N,body(Some(-19)) (Some 52) (Some 60),None);
(459%N,body(Some(-859)) (Some 76) (Some 84),None);
(460%N,body(Some(-199)) (Some(-30)) (Some 7),None);
(461%N,body(Some(-67)) (Some(-6)) (Some 7),None);
(462%N,body(Some(-5))None None,None);
(463%N,body(Some(-8))None None,None);
(464%N,body(Some(-4))None(Some 7),None);
(465%N,body(Some 4)None(Some 18),None);
(466%N,body(Some 31)None(Some 38),None);
(467%N,body(Some(-5))None(Some 19),None);
(468%N,body(Some(-7))None None,None);
(469%N,body(Some(-17)) (Some(-5))None,None);
(470%N,body(Some(-8)) (Some(-4))None,None);
(471%N,body(Some 4) (Some(-36)) (Some 7),None);
(472%N,body(Some 25)None(Some 20),None);
(473%N,body(Some 7)None None,None);
(474%N,body(Some 20)None None,None);
(475%N,body(Some(-31)) (Some(-30))None,None);
(476%N,body(Some(-17)) (Some(-10)) (Some 7),None);
(477%N,body(Some(-7)) (Some 3) (Some 21),None);
(478%N,body(Some(-27)) (Some(-6)) (Some 12),None);
(479%N,body(Some(-12))None(Some 29),None);
(480%N,body(Some(-23))None(Some 25),None);
(481%N,body(Some(-9))None(Some 44),None);
(482%N,body(Some(-3)) (Some(-10)) (Some 7),None);
(483%N,body(Some(-20)) (Some(-11)) (Some 45),None);
(484%N,body(Some(-123))None(Some 7),None);
(485%N,body(Some(-152)) (Some 31) (Some 40),None);
(486%N,body(Some(-5))None None,None);
(487%N,body(Some(-110)) (Some 29) (Some 39),None);
(488%N,body(Some(-118)) (Some 24) (Some 34),None);
(489%N,body(Some(-236)) (Some 37) (Some 47),None);
(490%N,body(Some 9)None None,None);
(491%N,body(Some 6)None None,None);
(492%N,body(Some(-15)) (Some(-3))None,None);
(493%N,body(Some(-25))None(Some 32),None);
(494%N,body(Some(-35)) (Some 35) (Some 43),None);
(495%N,body(Some(-27))None(Some 43),None);
(496%N,body(Some(-14)) (Some 36) (Some 45),None);
(497%N,body(Some(-65)) (Some(-21)) (Some 13),None);
(498%N,body(Some(-84)) (Some(-21)) (Some 13),None);
(499%N,body(Some(-152)) (Some(-21)) (Some 13),None);
(500%N,body(Some(-37)) (Some(-21)) (Some 67),None);
(501%N,body(Some 32) (Some 32) (Some 122),None);
(502%N,body(Some(-22)) (Some(-21)) (Some 80),None);
(503%N,body(Some 46) (Some 46) (Some 136),None);
(504%N,body(Some(-56)) (Some(-21)) (Some 60),None);
(505%N,body(Some(-68)) (Some(-21)) (Some 39),None);
(506%N,body(Some(-261)) (Some(-21)) (Some 13),None);
(507%N,body(Some(-51)) (Some(-21)) (Some 13),None);
(508%N,body(Some(-82)) (Some(-21)) (Some 13),None);
(509%N,body(Some(-81)) (Some(-21)) (Some 13),None);
(510%N,body(Some(-82)) (Some(-21)) (Some 13),None);
(511%N,body(Some(-81)) (Some(-21)) (Some 13),None);
(512%N,body(Some(-64)) (Some(-21)) (Some 13),None);
(513%N,body(Some(-84)) (Some(-17)) (Some 13),None);
(514%N,body(Some(-51)) (Some(-21)) (Some 13),None);
(515%N,body(Some(-51)) (Some(-21)) (Some 13),None);
(516%N,body(Some(-51)) (Some(-21)) (Some 13),None);
(517%N,body(Some(-28)) (Some(-17)) (Some 13),None);
(518%N,body(Some(-42)) (Some(-21)) (Some 13),None);
(519%N,body(Some(-52)) (Some(-21)) (Some 13),None);
(520%N,body(Some(-52)) (Some(-21)) (Some 13),None);
(521%N,body(Some(-57)) (Some(-21)) (Some 13),None);
(522%N,body(Some(-130)) (Some(-17)) (Some 13),None);
(523%N,body(Some(-16393)) (Some(-21)) (Some 13),None);
(524%N,body(Some 24)None(Some 21),None);
(525%N,body(Some(-43)) (Some(-17)) (Some 13),None);
(526%N,body(Some(-80)) (Some(-21)) (Some 13),None);
(527%N,body(Some 6) (Some 9) (Some 29),None);
(528%N,body(Some 6) (Some 9) (Some 29),None);
(529%N,body(Some 9) (Some 6) (Some 14),None);
(530%N,body(Some(-30)) (Some(-21)) (Some 18),None);
(531%N,body(Some(-39)) (Some(-21)) (Some 13),None);
(532%N,body(Some(-46)) (Some(-16)) (Some 38),None);
(533%N,body(Some 6) (Some 9) (Some 29),None);
(534%N,body(Some(-43)) (Some(-7)) (Some 13),None);
(535%N,body(Some(-23)) (Some(-21)) (Some 13),None);
(536%N,body(Some(-132)) (Some 9) (Some 18),None);
(537%N,body(Some(-15)) (Some 9) (Some 16),None);
(538%N,body(Some 31)None None,None);
(539%N,body(Some 24) (Some 9) (Some 21),None);
(540%N,body(Some 1)None None,None);
(541%N,body(Some(-20)) (Some(-35))None,None);
(542%N,body(Some(-37)) (Some 6) (Some 14),None);
(543%N,body(Some 4) (Some 6) (Some 14),None);
(544%N,body(Some(-49)) (Some 6) (Some 14),None);
(545%N,body(Some(-17)) (Some 23) (Some 30),None);
(546%N,body(Some(-356)) (Some(-20)) (Some 14),None);
(547%N,body(Some(-224))None(Some 32),None);
(548%N,body(Some(-234)) (Some(-164)) (Some 32),None);
(549%N,body(Some(-536)) (Some(-21)) (Some 22),None);
(550%N,body(Some(-1087)) (Some 6) (Some 13),None);
(551%N,body(Some(-252)) (Some(-17)) (Some 20),None);
(552%N,body(Some(-303)) (Some 6) (Some 13),None);
(553%N,body(Some(-7)) (Some 6) (Some 28),None);
(554%N,body(Some(-83)) (Some 19) (Some 57),None);
(555%N,body(Some(-6)) (Some 6) (Some 29),None);
(556%N,body(Some(-7)) (Some 6) (Some 28),None);
(557%N,body(Some 0) (Some 6) (Some 19),None);
(558%N,body(Some(-142)) (Some 11) (Some 17),None);
(559%N,body(Some 7) (Some 10) (Some 30),None);
(560%N,body(Some(-61)) (Some(-18)) (Some 16),None);
(561%N,body(Some(-46)) (Some 0) (Some 35),None);
(562%N,body(Some 6) (Some 9) (Some 29),None);
(563%N,body(Some(-47)) (Some(-1)) (Some 34),None);
(564%N,body(Some 1) (Some 6) (Some 20),None);
(565%N,body(Some(-50)) (Some 56) (Some 67),None);
(566%N,body(Some(-81)) (Some 25) (Some 57),None);
(567%N,body(Some(-139)) (Some(-19)) (Some 19),None);
(568%N,body(Some 6) (Some 9) (Some 29),None);
(569%N,body(Some(-92)) (Some(-21)) (Some 13),None);
(570%N,body(Some(-105)) (Some 19) (Some 57),None);
(571%N,body(Some(-45)) (Some 52) (Some 64),None);
(572%N,body(Some 7)None None,None);
(573%N,body(Some 2) (Some 6) (Some 21),None);
(574%N,body(Some(-43)) (Some(-17)) (Some 13),None);
(575%N,body(Some(-24)) (Some 6) (Some 86),None);
(576%N,body(Some(-48)) (Some(-21)) (Some 13),None);
(577%N,body(Some(-5)) (Some 6) (Some 30),None);
(578%N,body(Some 9) (Some 12) (Some 32),None);
(579%N,body(Some 9) (Some 12) (Some 32),None);
(580%N,body(Some 9) (Some 12) (Some 32),None);
(581%N,body(Some 9) (Some 12) (Some 32),None);
(582%N,body(Some(-13)) (Some 6) (Some 19),None);
(583%N,body(Some 9) (Some 12) (Some 32),None);
(584%N,body(Some(-16499)) (Some 139) (Some 148),None);
(585%N,body(Some(-35)) (Some(-24)) (Some 24),None);
(586%N,body(Some(-18)) (Some(-20)) (Some 14),None);
(587%N,body None(Some(-20)) (Some 14),None);
(588%N,body(Some(-1082)) (Some 7) (Some 34),None);
(589%N,body(Some(-6))None(Some 15),None);
(590%N,body(Some(-29)) (Some(-83)) (Some 7),None);
(591%N,body(Some(-52)) (Some 67) (Some 80),None);
(592%N,body(Some(-66)) (Some 61) (Some 70),None);
(593%N,body(Some(-114)) (Some 57) (Some 66),None);
(594%N,body(Some(-57)) (Some 52) (Some 64),None);
(595%N,body(Some 3) (Some(-39)) (Some 7),None);
(596%N,body(Some(-324)) (Some 54) (Some 66),None);
(597%N,body(Some 44)None(Some 27),None);
(598%N,body(Some 242) (Some 535) (Some 549),None);
(599%N,body(Some 546) (Some 549) (Some 574),None);
(600%N,body(Some(-10)) (Some 7) (Some 16),None);
(601%N,body(Some 9) (Some 79) (Some 80),None);
(602%N,body(Some(-38)) (Some 16) (Some 41),None);
(603%N,body(Some 237) (Some 243) (Some 269),None);
(604%N,body(Some 18)None None,None);
(605%N,body(Some(-63)) (Some 65) (Some 76),None);
(606%N,body(Some 177) (Some 234) (Some 259),None);
(607%N,body(Some(-16814)) (Some 10) (Some 18),None);
(608%N,body(Some(-155)) (Some 31) (Some 58),None);
(609%N,body(Some 23)None None,None);
(610%N,body(Some(-24)) (Some 54) (Some 57),None);
(611%N,body(Some(-53))None(Some 27),None);
(612%N,body(Some(-37)) (Some 76) (Some 69),None);
(613%N,body(Some 13) (Some 8) (Some 16),None);
(614%N,body(Some(-16440)) (Some 41) (Some 50),None);
(615%N,body(Some(-32972)) (Some 43) (Some 52),None);
(616%N,body(Some(-53)) (Some 76) (Some 84),None);
(617%N,body(Some(-16615)) (Some 7) (Some 14),None);
(618%N,body(Some(-33062)) (Some 19) (Some 23),None);
(619%N,body(Some 298) (Some 307) (Some 334),None);
(620%N,body(Some(-63))None(Some 18),None);
(621%N,body(Some(-3)) (Some 31) (Some 60),None);
(622%N,body(Some 107) (Some 141) (Some 170),None);
(623%N,body(Some 179) (Some 202) (Some 231),None);
(624%N,body(Some 174) (Some 197) (Some 226),None);
(625%N,body(Some 74) (Some 123) (Some 149),None);
(626%N,body(Some 156) (Some 11) (Some 21),None);
(627%N,body(Some(-97))None None,None);
(628%N,body(Some(-7))None None,None);
(629%N,body(Some(-6))None None,None);
(630%N,body(Some 5)None(Some 7),None);
(631%N,body(Some(-233))None(Some 35),None);
(632%N,body(Some 140) (Some 11) (Some 21),None);
(633%N,body(Some(-21))None None,None);
(634%N,body(Some(-279))None(Some 27),None);
(635%N,body(Some(-90))None None,None);
(636%N,body(Some(-44))None None,None);
(637%N,body(Some(-88))None None,None);
(638%N,body(Some(-34))None(Some 7),None);
(639%N,body(Some(-73))None(Some 21),None);
(640%N,body(Some(-38))None(Some 7),None);
(641%N,body(Some(-201)) (Some 52) (Some 60),None);
(642%N,body(Some(-28))None(Some 15),None);
(643%N,body(Some(-108))None(Some 22),None);
(644%N,body(Some(-11))None(Some 32),Some(body(Some(-14))None(Some 29)));
(645%N,body(Some(-57))None(Some 55),None);
(646%N,body(Some 139)None(Some 251),None);
(647%N,body(Some(-23))None(Some 24),None);
(648%N,body(Some 28)None None,None);
(649%N,body(Some 20)None None,None);
(650%N,body(Some(-86))None(Some 276),None);
(651%N,body(Some(-22))None(Some 215),None);
(652%N,body(Some(-154))None(Some 180),None);
(653%N,body(Some(-5))None(Some 197),None);
(654%N,body(Some 145)None(Some 427),None);
(655%N,body(Some 135) (Some 154) (Some 378),None);
(656%N,body(Some 102) (Some 143) (Some 369),None);
(657%N,body(Some 717) (Some 348) (Some 357),None);
(658%N,body(Some(-11))None(Some 32),None);
(659%N,body(Some(-98))None(Some 22),None);
(660%N,body(Some(-34))None(Some 18),None);
(661%N,body(Some(-39))None(Some 7),Some(body(Some(-42))None(Some 1)));
(662%N,body(Some(-26))None(Some 20),None);
(663%N,body(Some(-46))None(Some 0),None);
(664%N,body(Some(-21))None(Some 57),None);
(665%N,body(Some(-127))None(Some 28),None);
(666%N,body(Some(-79))None(Some 55),None);
(667%N,body(Some(-37))None(Some 22),None);
(668%N,body(Some(-167)) (Some 42) (Some 50),None);
(669%N,body(Some(-169)) (Some 40) (Some 49),None);
(670%N,body(Some(-22)) (Some 14) (Some 43),None);
(671%N,body(Some(-33)) (Some 45) (Some 55),None);
(672%N,body(Some(-35))None(Some 33),None);
(673%N,body(Some(-35))None(Some 23),None);
(674%N,body(Some(-36))None(Some 7),None);
(675%N,body(Some(-35))None(Some 21),None);
(676%N,body(Some(-49))None None,None);
(677%N,body(Some(-30))None None,None);
(678%N,body(Some(-101))None(Some 17),None);
(679%N,body(Some(-71))None(Some 18),None);
(680%N,body(Some(-217))None(Some 34),None);
(681%N,body(Some(-57))None None,None);
(682%N,body(Some(-710)) (Some 52) (Some 61),None);
(683%N,body(Some(-139)) (Some(-68)) (Some 23),None);
(684%N,body(Some(-521)) (Some 55) (Some 65),None);
(685%N,body(Some(-189)) (Some 79) (Some 100),None);
(686%N,body(Some(-143))None(Some 18),None);
(687%N,body(Some(-72))None(Some 18),None);
(688%N,body(Some(-36))None(Some 35),None);
(689%N,body(Some(-37))None(Some 7),None);
(690%N,body(Some(-31))None(Some 13),None);
(691%N,body(Some(-595)) (Some 39) (Some 49),None);
(692%N,body(Some(-96)) (Some(-41)) (Some 37),None);
(693%N,body(Some(-1755)) (Some 41) (Some 51),None);
(694%N,body(Some 550) (Some 633) (Some 739),None);
(695%N,body(Some 10)None(Some 40),None);
(696%N,body(Some 86) (Some 95) (Some 175),None);
(697%N,body(Some(-135))None(Some 26),None);
(698%N,body(Some 21) (Some 39) (Some 52),None);
(699%N,body(Some 27) (Some 63) (Some 71),None);
(700%N,body(Some 608) (Some 756) (Some 766),None);
(701%N,body(Some(-93)) (Some 30) (Some 39),None);
(702%N,body(Some(-86)) (Some 31) (Some 40),None);
(703%N,body(Some 462) (Some 736) (Some 748),None);
(704%N,body(Some 8836) (Some 13) (Some 22),None);
(705%N,body(Some(-3))None None,None);
(706%N,body(Some 3)None None,Some(body(Some 3)None None));
(707%N,body(Some(-19))None None,None);
(708%N,body(Some 1)None None,None);
(709%N,body(Some(-19))None None,None);
(710%N,body(Some 5)None(Some 33),None);
(711%N,body(Some(-46))None(Some 7),None);
(712%N,body(Some 15)None(Some 39),None);
(713%N,body(Some 0)None(Some 28),None);
(714%N,body(Some(-399))None(Some 7),Some(body(Some(-402))None(Some(-374))));
(715%N,body(Some(-404))None(Some 2),None);
(716%N,body(Some(-374))None(Some 32),None);
(717%N,body(Some(-404))None(Some 2),None);
(718%N,body(Some(-9))None None,Some(body(Some(-9))None None));
(719%N,body(Some(-24))None(Some 7),None);
(720%N,body(Some 31)None(Some 60),None);
(721%N,body(Some(-336))None(Some 81),None);
(722%N,body(Some 12)None(Some 50),None);
(723%N,body(Some(-395))None(Some 14),Some(body(Some(-398))None(Some 11)));
(724%N,body(Some(-372))None(Some 14),None);
(725%N,body(Some 128)None(Some 7),None);
(726%N,body(Some 63)None(Some 71),None);
(727%N,body(Some 66)None(Some 92),None);
(728%N,body(Some(-415))None(Some 23),None);
(729%N,body(Some(-102))None(Some 15),None);
(730%N,body(Some(-103))None(Some 15),None);
(731%N,body(Some(-21))None None,None);
(732%N,body(Some 15)None None,None);
(733%N,body(Some 20)None(Some 30),None);
(734%N,body(Some 32)None(Some 43),None);
(735%N,body(Some 8)None(Some 65),None);
(736%N,body(Some 99)None(Some 106),None);
(737%N,body(Some 22)None(Some 33),None);
(738%N,body(Some 65)None(Some 72),None);
(739%N,body(Some(-1027))None(Some 8),None);
(740%N,body(Some(-668))None(Some 88),None);
(741%N,body(Some 3)None(Some 14),None);
(742%N,body(Some(-774))None(Some 7),None);
(743%N,body(Some(-1744))None(Some 41),None);
(744%N,body(Some(-228)) (Some 42) (Some 51),None);
(745%N,body(Some(-374))None(Some 40),None);
(746%N,body(Some(-102))None(Some 15),None);
(747%N,body(Some(-103))None(Some 15),None);
(748%N,body(Some(-213))None(Some 15),None);
(749%N,body(Some 122)None(Some 137),None);
(750%N,body(Some 37)None(Some 98),None);
(751%N,body(Some 317)None(Some 328),None);
(752%N,body(Some(-8900)) (Some 42) (Some 50),None);
(753%N,body(Some(-263)) (Some 40) (Some 49),None);
(754%N,body(Some(-12738)) (Some 40) (Some 115),None);
(755%N,body(Some(-102))None(Some 15),None);
(756%N,body(Some(-305))None(Some 28),None);
(757%N,body(Some(-300)) (Some 38) (Some 48),None);
(758%N,body(Some(-26428)) (Some 71) (Some 78),None);
(759%N,body(Some(-26438)) (Some 61) (Some 68),None);
(760%N,body(Some 229)None(Some 244),None);
(761%N,body(Some(-48176)) (Some 64) (Some 72),None);
(762%N,body(Some(-4662))None(Some 167),None);
(763%N,body(Some(-518)) (Some 39) (Some 49),None);
(764%N,body(Some(-278)) (Some 51) (Some 62),None);
(765%N,body(Some(-336080)) (Some 101) (Some 99),None);
(766%N,body(Some 100)None None,None);
(767%N,body(Some(-7))None None,None);
(768%N,body(Some(-102))None(Some 15),None);
(769%N,body(Some 49)None(Some 61),None);
(770%N,body(Some(-3828))None(Some 53),None);
(771%N,body(Some(-123))None(Some 38),None);
(772%N,body(Some(-111)) (Some 41) (Some 51),None);
(773%N,body(Some(-1010))None(Some 109),None);
(774%N,body(Some(-1122))None(Some 26),Some(body(Some(-1125))None(Some 23)));
(775%N,body(Some 133)None(Some 162),None);
(776%N,body(Some(-1808)) (Some 40) (Some 125),None);
(777%N,body(Some(-87)) (Some 61) (Some 72),Some(body(Some(-90)) (Some 58) (Some 69)));
(778%N,body(Some(-131))None(Some 15),None);
(779%N,body(Some 5)None None,None);
(780%N,body(Some(-102))None(Some 15),None);
(781%N,body(Some 88)None(Some 99),None);
(782%N,body(Some(-9518)) (Some 40) (Some 123),None);
(783%N,body(Some(-90)) (Some 12) (Some 31),None);
(784%N,body(Some(-242)) (Some 41) (Some 51),None);
(785%N,body(Some(-86)) (Some 40) (Some 49),None);
(786%N,body(Some(-2270)) (Some 39) (Some 101),Some(body(Some(-2273)) (Some 36) (Some 98)));
(787%N,body(Some 223) (Some 211) (Some 273),None);
(788%N,body(Some(-1702)) (Some 56) (Some 65),None);
(789%N,body(Some(-206)) (Some 61) (Some 72),None);
(790%N,body(Some(-7666)) (Some 40) (Some 125),None);
(791%N,body(Some(-11740)) (Some 42) (Some 133),None);
(792%N,body(Some(-28104)) (Some 51) (Some 61),None);
(793%N,body(Some(-290)) (Some 51) (Some 61),None);
(794%N,body(Some(-3)) (Some 2) (Some 84),None);
(795%N,body(Some(-2273))None(Some 31),None);
(796%N,body(Some(-7334))None(Some 67),None);
(797%N,body(Some 17)None(Some 54),None);
(798%N,body(Some(-1860)) (Some 40) (Some 275),None);
(799%N,body(Some(-9256)) (Some 54) (Some 97),None);
(800%N,body(Some(-4531)) (Some 41) (Some 50),None);
(801%N,body(Some(-21767)) (Some 40) (Some 126),None);
(802%N,body(Some(-207)) (Some 42) (Some 52),None);
(803%N,body(Some(-7731)) (Some 39) (Some 49),None);
(804%N,body(Some(-29707)) (Some 55) (Some 142),None);
(805%N,body(Some 110) (Some 28) (Some 74),None);
(806%N,body(Some 93) (Some 101) (Some 112),None);
(807%N,body(Some(-19))None(Some 22),None);
(808%N,body(Some(-337707)) (Some 41) (Some 51),None);
(809%N,body(Some 8844) (Some 24) (Some 34),None);
(810%N,body(Some 266) (Some 170) (Some 305),None);
(811%N,body(Some 124) (Some 173) (Some 179),None);
(812%N,body(Some 446) (Some 448) (Some 506),None);
(813%N,body(Some 214) (Some 263) (Some 269),None);
(814%N,body(Some(-81)) (Some 40) (Some 50),None);
(815%N,body(Some 76) (Some 119) (Some 162),None);
(816%N,body(Some 139) (Some 179) (Some 264),None);
(817%N,body(Some(-59)) (Some 39) (Some 53),None);
(818%N,body(Some 9854) (Some 8857) (Some 8866),None);
(819%N,body(Some(-7))None None,None);
(820%N,body(Some(-7))None None,None);
(821%N,body(Some 235) (Some 236) (Some 289),None);
(822%N,body(Some 37) (Some 101) (Some 107),None);
(823%N,body(Some 415) (Some 432) (Some 490),None);
(824%N,body(Some 127) (Some 191) (Some 197),None);
(825%N,body(Some(-146)) (Some 6) (Some 15),None);
(826%N,body(Some 46) (Some 104) (Some 147),None);
(827%N,body(Some 109) (Some 164) (Some 249),None);
(828%N,body(Some(-89)) (Some 24) (Some 38),None);
(829%N,body(Some(-39))None(Some 16),None);
(830%N,body(Some 29) (Some 26) (Some 38),None);
(831%N,body(Some(-175)) (Some 41) (Some 64),None);
(832%N,body(Some(-101)) (Some 30) (Some 40),None);
(833%N,body(Some(-316)) (Some 39) (Some 49),None);
(834%N,body(Some(-379)) (Some 11) (Some 18),None);
(835%N,body(Some(-190))None(Some 19),None);
(836%N,body(Some(-542)) (Some(-126)) (Some 32),None);
(837%N,body(Some 325) (Some 602) (Some 615),None);
(838%N,body(Some(-16362)) (Some 42) (Some 50),None);
(839%N,body(Some(-141)) (Some(-65)) (Some 19),None);
(840%N,body(Some(-109))None(Some 19),None);
(841%N,body(Some(-41))None None,None);
(842%N,body(Some(-138))None(Some 7),None);
(843%N,body(Some(-434)) (Some(-3)) (Some 19),None);
(844%N,body(Some(-10))None(Some 9),None);
(845%N,body(Some(-28)) (Some 7) (Some 102),None);
(846%N,body(Some(-39)) (Some 33) (Some 42),None);
(847%N,body(Some(-211)) (Some 49) (Some 53),None);
(848%N,body(Some(-1129)) (Some(-5)) (Some 7),None);
(849%N,body(Some(-35)) (Some 12) (Some 28),None);
(850%N,body(Some(-605)) (Some 53) (Some 64),None);
(851%N,body(Some 23)None(Some 31),None);
(852%N,body(Some 36) (Some 30) (Some 44),None);
(853%N,body(Some(-331)) (Some 55) (Some 65),None);
(854%N,body(Some(-33531)) (Some 36) (Some 46),None);
(855%N,body(Some(-7))None None,None);
(856%N,body(Some(-7))None None,None);
(857%N,body(Some(-77))None(Some 26),None);
(858%N,body(Some(-37)) (Some 25) (Some 36),None);
(859%N,body(Some(-108)) (Some 30) (Some 40),None);
(860%N,body(Some(-267)) (Some 154) (Some 167),None);
(861%N,body(Some(-272)) (Some 173) (Some 187),None);
(862%N,body(Some(-342)) (Some 25) (Some 40),None);
(863%N,body(Some(-36593)) (Some 122) (Some 134),None);
(864%N,body(Some(-5)) (Some 32) (Some 41),None);
(865%N,body(Some(-192)) (Some 156) (Some 166),None);
(866%N,body(Some(-79)) (Some 37) (Some 44),None);
(867%N,body(Some(-1198)) (Some 129) (Some 145),None);
(868%N,body(Some(-20101)) (Some 139) (Some 154),None);
(869%N,body(Some(-103789)) (Some 29) (Some 38),None);
(870%N,body(Some(-103781)) (Some 42) (Some 50),None);
(871%N,body(Some(-103773)) (Some 55) (Some 62),None);
(872%N,body(Some(-103765)) (Some 68) (Some 74),None);
(873%N,body(Some(-103757)) (Some 81) (Some 86),None);
(874%N,body(Some(-103749)) (Some 94) (Some 98),None);
(875%N,body(Some(-103741)) (Some 107) (Some 110),None);
(876%N,body(Some(-103733)) (Some 120) (Some 122),None);
(877%N,body(Some 108) (Some 135) (Some 136),None)
]None.

Theorem guest_wtable_checked:YhwJ Yhvo(Z.of_N 13)guest_wdata QdrZ.metered=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem guest_wentry_checked:Yhwu 13 guest_wdata 0 2875=true.
Proof. vm_compute;reflexivity. Qed.
End Qdre.

Module Qdrf.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.

Import Qa4N.

Import Qa4q.


Import QcIJ QcIg QcIh QcIi QcIq QcIz Qdql QdrZ Qdra Qdre.
Import ZArith.
Open Scope N_scope.


 
Lemma renamed_halts {c F} :halt_assum F c(fromAList metered).
Proof. eapply Yalf. rewrite lookup_fromAList. vm_compute. reflexivity. Qed.
Lemma word_flatten_finish {c F} (s:stackSem.state 64 c F)wr out:
code s=fromAList metered ->YT1 wr out ->
let r:=OPTION_MAP gc.compile_result wr in
halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success/\
(forall u:stackSem.state 64 c F,subspt(code s) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u/\ clock v=clock u-1).
Proof.
intros code_ok result. destruct wr as[[|ret v| | | | | |]|];cbn[YT1]in result;try contradiction.
all:lazymatch type of result with _/\ _=>destruct result as[-> ->];right;exists 1;split; [reflexivity|];split;[reflexivity|rewrite code_ok;exact renamed_halts]
|_=>subst out;left;reflexivity end.
Qed.

Local Opaque metered.
Definition weighted_entry_rate(c F:Type) (cost:work 64->N) (R B:N) :Prop:=
forall(s1:stackSem.state 64 c F)r s2 t1 out,
code s1=fromAList metered ->
(forall i,FST(SND(compile_oracle s1 i))=[]) ->evaluate(Call None(inl 0)None,s1)=(r,s2) ->
state_rel s1 t1 ->loc_to_pc 0 0(labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success/\
(forall u:stackSem.state 64 c F,subspt(code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None(inl n)None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u/\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2/\ YHQ cost(labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.

Theorem guest_weighted_entry_table {c F} W R d B:
YhwJ W(Z.of_N R)d metered=true ->Yhwu R d 0 B=true ->
weighted_entry_rate c F(Yo6 W)R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact(Yhwx W R d metered B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.

 
Theorem guest_weighted_entry_tight {c F} :weighted_entry_rate c F(Yo6 Yhvo)13 2875.
Proof. exact(guest_weighted_entry_table Yhvo 13 guest_wdata 2875 guest_wtable_checked guest_wentry_checked). Qed.

Theorem stack_to_lab_at_weight {c F} cost R B(s:stackSem.state 64 c F) (t:labSem.state 64 c F)limit out:
weighted_entry_rate c F cost R B ->
code s=fromAList metered -> (forall i,FST(SND(compile_oracle s i))=[]) ->
state_rel s t ->loc_to_pc 0 0(labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit/\ evaluate(Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YT1 wr out) ->
exists ticks u,labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
YHQ cost(labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start(fuel&wr&v&bound&exec&result).
destruct(rate(set_clock fuel s)_ v(labSem.set_clock fuel t)out cod empty exec
(state_rel_with_clock fuel s t related)start(word_flatten_finish(set_clock fuel s)wr out cod result))
as(ticks&u&run&trace&total).
exists ticks,u. split;[exact run|].
change(YHQ cost(labSem.set_clock ticks t)<=R*(fuel-clock v)+B)in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End Qdrf.

Module Qdrg.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa4k.


Import Qa4l.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qa4m.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4n Qa4I Qa4J Qa4K Qa4N.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qa4o Qa4p Q09 Qa1v Qnh Qaj QfG Qa4P Qa4t.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QcIF QcIb.

Import QcIc QcIg QcIh QcIi QcIj QcIk Qdrc Qdrf Qdrd.
Definition renamed_run input ms out fuel:Prop:=exists wr v,
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YT1 wr out.
Definition covered_starts(P:_ ->_ ->_ ->Prop) :Prop:=
forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->P input ms out.
Definition renamed_run_budget limit:Prop:=
covered_starts(fun input ms out=>exists fuel,fuel<=limit/\ renamed_run input ms out fuel).

 
Definition native_rate x y:Prop:=forall input ms out fuel,
target_state_rel riscvTarget bootstrapEndpoint ms ->renamed_run input ms out fuel ->Yhuz input ms(x*fuel+y).

Theorem certificate_at_native_rate x y limit:native_rate x y ->renamed_run_budget limit ->
Certificate(YVt baselineSubmission(23077+(x*limit+y))) (finite(23077+(x*limit+y))).
Proof.
intros rate runs. apply Yhv1;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct(runs input gas out events src covered ms R)as(fuel&bound&run).
apply(Yhv0 input ms(x*fuel+y));[|exact(rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.



 
Theorem weighted_native_rate cost R B:Yhvy cost=true ->
weighted_entry_rate lab_to_target.config HostMemory cost R B ->native_rate R B.
Proof.
intros checked rate input ms out fuel Rel(wr&v&run&outcome).
destruct(stack_to_lab_at_weight cost R B(named_start input ms) (guest_lab_start input ms)fuel out rate eq_refl(fun _=>eq_refl)
(named_start_related input ms) (named_entry_location input ms)
(ex_intro _ fuel(ex_intro _ wr(ex_intro _ v(conj(N.le_refl _) (conj run outcome))))))
as(ticks&u&exec&total).
exact(Yhv0 input ms _ _ total(weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.

Theorem guest_native_rate:native_rate 13 2875.
Proof. exact(weighted_native_rate(Yo6 Yhvo)13 2875 Yhw0 guest_weighted_entry_tight). Qed.

 
Definition weighted_score limit:=23077+(13*limit+2875).
Theorem weighted_run_certificate limit:renamed_run_budget limit ->
Certificate(YVt baselineSubmission(weighted_score limit)) (finite(weighted_score limit)).
Proof. exact(certificate_at_native_rate 13 2875 limit guest_native_rate). Qed.
End Qdrg.

Module Qdrh.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.
Import stack_rawcall.
Import wordLang(word_loc,Word,Loc).
Import sptree(spt,LN,lookup,domain,fromAList,toAList,insert,union,subspt).
Open Scope N_scope.



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import Qa3s Qa3w Qa3x.


Import Qa3y Qdql Qdqv Qdqx Qa3r.

Import QdrZ.
Lemma reachable_metered:YajQ 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F)oracle rename_oracle bm space fuel r u:
let removed:=stack_namesProof.make_init YOm(fromAList measured_removed)rename_oracle s in
let before:=make_init_any YHc YCy bm space oracle false(asm.addr_offset ac)YyH(fromAList allocated)removed in
discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location oracle allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList metered ->
compile_oracle s=(I ## (stack_names.compile YOm ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None(inl bvl_to_bvi.InitGlobals_location)None,set_clock fuel before)=(r,u) ->r<>Some Error ->
exists v,evaluate(Call None(inl 0)None,set_clock(fuel+1)s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct(Yajs 6 YHc YCy bm space YyH bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac)allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate)empty run ok)
as(v&exec&trace).
rewrite<-renamed_eq in code_ok.
destruct(Yajv YOm measured_removed rename_oracle s 0(fuel+1)r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec)as(w&named&events).
exists w;split; [exact named|now rewrite events].
Qed.
End Qdrh.

Module Qdri.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist.

Import llist.
Import lprefix_lub.
Import misc.
Import ffi.
Import asm.
Import backend_common stackLang.


Import stackSem stackProps.

Section Init.
Context {a:N} {c ffi_t:Type}.
Local Ltac stk_fields:=
cbn[regs fp_regs store stack stack_space memory mdomain sh_mdomain bitmaps compile
compile_oracle code_buffer data_buffer gc_fun use_stack use_store use_alloc clock code
ffi ffi_save_regs be
set_regs set_fp_regs set_store_fld set_stack set_stack_space set_memory set_mdomain
set_sh_mdomain set_bitmaps set_compile set_compile_oracle set_code_buffer
set_data_buffer set_gc_fun set_use_stack set_use_store set_use_alloc set_clock set_code
set_ffi set_ffi_save_regs set_be
set_var set_fp_var set_store empty_env dec_clock unset_var I fst snd]in*.
Lemma YlnE i(s:state a c ffi_t)k:
inst i(set_code k s) =OPTION_MAP(fun s=>set_code k s) (inst i s).
Proof.
assert(W:forall e,word_exp(set_code k s)e=word_exp s e)by(apply word_exp_cong;reflexivity).
assert(V:forall xs,get_vars xs(set_code k s) =get_vars xs s).
{ induction xs as[|x0 xs IH];cbn; [reflexivity|]. rewrite IH;reflexivity. }
assert(M:forall x y,mem_store x y(set_code k s) =OPTION_MAP(fun s=>set_code k s) (mem_store x y s)).
{ intros;unfold mem_store;stk_fields. destruct(classical_dec _);reflexivity. }
destruct i as[| |x|m r[ad w] |f]; [| |destruct x|destruct m|destruct f];
cbn[inst];unfold assign;rewrite ?W, ?V;try reflexivity;
unfold get_var,mem_load,get_fp_var;stk_fields;
repeat(rewrite ?M;cbn[option_map];
match goal with
| |- context[match ?x with _=>_ end] =>destruct x eqn:?;cbn beta iota zeta
end);
first[reflexivity|cbn[option_map]in*;congruence].
Qed.
Fixpoint independent(p:prog a) :=
match p with
|Seq l r|If _ _ _ l r=>independent l&&independent r
|Inst _|Skip=>true
|LocValue _ i j=> (i=? 1)%N&& (j=? 0)%N
|_=>false end.
Lemma YlnF:forall(prog0:prog a) (st:state a c ffi_t)t k,
evaluate(prog0,st)=(None,t) ->independent prog0=true ->
loc_check k(1%N,0%N) ->
evaluate(prog0,set_code k st)=(None,set_code k t).
Proof.
induction prog0;intros st t k H Hn L;cbn[independent]in Hn;try discriminate;
rewrite evaluate_eqn in H|- *;cbn[evaluate_body]in H|- *.
- injection H as<-;reflexivity.
- rewrite YlnE. destruct(inst i st); [injection H as<-;reflexivity|discriminate].
- apply andb_prop in Hn as[Hn1 Hn2]. rewrite !fix_clock_evaluate in*.
destruct(evaluate(prog0_1,st))as[[r|]s1]eqn:E1;[discriminate|].
rewrite(IHprog0_1 st s1 k E1 Hn1 L). now apply IHprog0_2.
- apply andb_prop in Hn as[Hn1 Hn2].
replace(get_var_imm r(set_code k st))with(get_var_imm r st)by(destruct r;reflexivity).
change(get_var n(set_code k st))with(get_var n st).
destruct(get_var n st), (get_var_imm r st);try discriminate.
destruct(wordSem.word_cmp c0 w w0)as[[]|];try discriminate.
+now apply IHprog0_1.
+now apply IHprog0_2.
- apply andb_prop in Hn as[E F]. apply N.eqb_eq in E,F;subst.
destruct(classical_dec _)in H;[|discriminate].
destruct(classical_dec _);[injection H as<-;reflexivity|contradiction].
Qed.
End Init.
End Qdri.

Module Qdrj.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import Qdql Qdrc Qdqx Qdr3 Qdrh QdrZ Qdri.

Local Opaque metered ds measured_removed allocated.

Lemma YlnG:
EVERY(fun '(n,p) =>andb(stackProps.reg_bound p YyH) (backend_common.stack_num_stubs<=? n+1)%N)allocated.
Proof. vm_compute;reflexivity. Qed.
End Qdrj.

Module Qdrk.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang(word_loc,Word,Loc).
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,
mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qa3i Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o Qa3p.


Import Qa3q Qa3y.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import Qa44 Qa42 Qa41.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import Qa45 Qa46 Qa4i Qa4j.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import Qdql Qdrc Qdrd Qdqx Qdr3 Qdrh QdrZ Qdri Qdrj.

Local Opaque metered ds measured_removed allocated.
Definition removed_start input ms:=
stack_namesProof.make_init YOm(fromAList measured_removed)stack_oracle(named_start input ms).
Lemma YlnH input ms:
removed_start input ms=stackSem.set_code(fromAList measured_removed) (QdrC.removed_start input ms).
Proof.
unfold removed_start,QdrC.removed_start,named_start,QdrA.named_start.
unfold Qdrc.guest_lab_start,Qdr9.guest_lab_start.
generalize Qdrb.measured_sections Qdr8.measured_sections.
generalize(fromAList metered) (fromAList Qdqy.metered)
(fromAList measured_removed) (fromAList Qdr1.measured_removed).
abstract(intros;reflexivity).
Qed.
Lemma YlnI:1 IN sptree.domain(fromAList measured_removed).
Proof.
rewrite<-QdrZ.removed_eq. generalize allocated.
abstract(intros a;apply sptree.domain_lookup;eexists;rewrite sptree.lookup_fromAList;reflexivity).
Qed.
Lemma YlnJ(s:stackSem.state 64 lab_to_target.config HostMemory) :
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location stack_oracle Qdr1.allocated s ->
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location stack_oracle allocated(stackSem.set_code(fromAList measured_removed)s).
Proof.
intros H. destruct H as
(_&OR&CO&_&SP&_&SAVE&ST&STO&AL&LIMIT).
unfold stack_removeProof.discharge_these.
split;[exact YlnG|]. split;[exact OR|]. split;[exact CO|].
split;[rewrite QdrZ.removed_eq;reflexivity|]. split;[exact SP|].
split.
- exact YlnI.
- exact(conj SAVE(conj ST(conj STO(conj AL LIMIT)))).
Qed.
Lemma named_discharge input ms:
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location stack_oracle allocated(removed_start input ms).
Proof.
rewrite YlnH. apply YlnJ,QdrC.named_discharge.
Qed.
Import QdrB.
Lemma removed_memory_setup input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these(removed_start input ms)bitmaps 0.
Proof.
intro R. rewrite YlnH. generalize(QdrC.removed_memory_setup input ms R).
generalize(QdrC.removed_start input ms). abstract(intros s H;exact H).
Qed.

Definition allocated_start input ms:=
stack_removeProof.make_init_any YHc YCy bitmaps 0 stack_oracle false(asm.addr_offset ac)
YyH(fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms:=Qdr2.guest_raw_input stack_oracle(allocated_start input ms).

Lemma YlnK(t:stackSem.state 64 lab_to_target.config HostMemory)cd cd' k g off reg bm co:
stack_removeProof.init_reduce g false off reg cd bm 0 co(stackSem.set_code k t) =
stackSem.set_code cd(stack_removeProof.init_reduce g false off reg cd' bm 0 co t).
Proof.
unfold stack_removeProof.init_reduce.
assert(Eregs:stackSem.regs(stackSem.set_code k t)=stackSem.regs t)by reflexivity. rewrite Eregs.
assert(Efp_regs:stackSem.fp_regs(stackSem.set_code k t)=stackSem.fp_regs t)by reflexivity. rewrite Efp_regs.
assert(Ememory:stackSem.memory(stackSem.set_code k t)=stackSem.memory t)by reflexivity. rewrite Ememory.
assert(Esh_mdomain:stackSem.sh_mdomain(stackSem.set_code k t)=stackSem.sh_mdomain t)by reflexivity. rewrite Esh_mdomain.
assert(Ecompile:stackSem.compile(stackSem.set_code k t)=stackSem.compile t)by reflexivity. rewrite Ecompile.
assert(Ecode_buffer:stackSem.code_buffer(stackSem.set_code k t)=stackSem.code_buffer t)by reflexivity. rewrite Ecode_buffer.
assert(Egc_fun:stackSem.gc_fun(stackSem.set_code k t)=stackSem.gc_fun t)by reflexivity. rewrite Egc_fun.
assert(Eclock:stackSem.clock(stackSem.set_code k t)=stackSem.clock t)by reflexivity. rewrite Eclock.
assert(Effi:stackSem.ffi(stackSem.set_code k t)=stackSem.ffi t)by reflexivity. rewrite Effi.
assert(Effi_save_regs:stackSem.ffi_save_regs(stackSem.set_code k t)=stackSem.ffi_save_regs t)by reflexivity. rewrite Effi_save_regs.
assert(Ebe:stackSem.be(stackSem.set_code k t)=stackSem.be t)by reflexivity. rewrite Ebe.
cbv beta iota zeta delta[stackSem.set_code stackSem.regs stackSem.fp_regs stackSem.store stackSem.stack stackSem.stack_space stackSem.memory stackSem.mdomain stackSem.sh_mdomain stackSem.bitmaps stackSem.compile stackSem.compile_oracle stackSem.code_buffer stackSem.data_buffer stackSem.gc_fun stackSem.use_stack stackSem.use_store stackSem.use_alloc stackSem.clock stackSem.ffi stackSem.ffi_save_regs stackSem.be].
reflexivity.
Qed.
Lemma YlnL(t:stackSem.state 64 lab_to_target.config HostMemory)k:
Qdr2.guest_raw_input stack_oracle(stackSem.set_code k t)=Qdr2.guest_raw_input stack_oracle t.
Proof. destruct t;reflexivity. Qed.
Lemma recover(t:stackSem.state 64 lab_to_target.config HostMemory)cd cd' k:
Qdr2.guest_raw_input stack_oracle(stack_removeProof.init_reduce YHc false(asm.addr_offset ac)YyH cd bitmaps 0 stack_oracle(stackSem.set_code k t)) =
Qdr2.guest_raw_input stack_oracle(stack_removeProof.init_reduce YHc false(asm.addr_offset ac)YyH cd' bitmaps 0 stack_oracle t).
Proof.
rewrite(YlnK t cd cd' k). apply YlnL.
Qed.
Lemma YlnM input ms:target_state_rel riscvTarget bootstrapEndpoint ms ->
compiled_stack_start input ms=QdrC.compiled_stack_start input ms.
Proof.
intros R.
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(named_discharge input ms) (removed_memory_setup input ms R)))as(v&opt&_).
destruct(stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj(QdrC.named_discharge input ms) (QdrC.removed_memory_setup input ms R)))as(w&old&_).
unfold compiled_stack_start,QdrC.compiled_stack_start,allocated_start,QdrC.allocated_start,stack_removeProof.make_init_any.
rewrite opt,old.
destruct(stackSem.evaluate(stack_remove.init_code YHc YCy YyH,QdrC.removed_start input ms))as[[r|]t]eqn:E.
{ unfold stack_removeProof.make_init_opt in old. rewrite E in old;discriminate. }
assert(L:stackSem.loc_check(fromAList measured_removed) (1,0)).
{ left. split;[reflexivity|exact YlnI]. }
pose proof(YlnF _ _ _ _ E ltac:(vm_compute;reflexivity)L)as T.
rewrite<-YlnH in T.
rewrite(Qa4n.YalY _ _ _ _ _ _ _ _ _ _ _ _ T opt),
(Qa4n.YalY _ _ _ _ _ _ _ _ _ _ _ _ E old).
exact(recover t(fromAList allocated) (fromAList Qdr1.allocated) (fromAList measured_removed)).
Qed.
End Qdrk.

Module Qdrl.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.

 
Definition C:N:=64.
Definition rates3:Type:=(N*N*N)%type.
Definition charge(z:rates3) (r e:N) :=
N.max(snd z) (N.max(fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Section Segments.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee(p:wordLang.prog a)(ret raise cont br post:N):N:=
match p with
|wordLang.Seq l r=>fee l ret raise cont br(fee r ret raise cont br post)
|wordLang.If _ _ _ l r=>N.max(fee l ret raise cont br post)(fee r ret raise cont br post)
|wordLang.Loop _ b _=>fee b ret raise 0 post 0
|wordLang.Call None d _ _=>charge(extra d)ret raise
|wordLang.Call(Some(_,(_, (q,_))))d _ h=>charge(extra d) (fee q ret raise cont br post) (match h with None=>raise|Some(_, (t,_))=>fee t ret raise cont br post end)
|wordLang.Tick=>post-1
|wordLang.Raise _=>raise+2
|wordLang.ShareInst _ _ _=>post+2
|wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret
|_=>post end.

Fixpoint checked(p:wordLang.prog a)(r e c b k:N):bool:=
match p with
|wordLang.Seq x y=>checked x r e c b(fee y r e c b k)&&checked y r e c b k
|wordLang.If _ _ _ x y=>checked x r e c b k&&checked y r e c b k
|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v-1 in
(fee x r e l k l<=?v)&&checked x r e l k l
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>checked q r e c b k&&match h with None=>true|Some(_, (t,_))=>checked t r e c b k end
|_=>true end.
Fixpoint supported(p:wordLang.prog a) :bool:=
match p with
|wordLang.Break n|wordLang.Continue n=>n=?0
|wordLang.Call _ None _ _=>false
|wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l&&supported r
|wordLang.Loop _ b _=>supported b
|wordLang.Call(Some(_,(_, (q,_))))_ _ h=>supported q&&match h with None=>true|Some(_, (t,_))=>supported t end
|wordLang.Call None _ _ None=>true
|_=>match Yal8 p with Some _=>true|None=>false end end.
End Segments.


Definition pair {a} x(p:wordLang.prog a):=(fee x p C 0 0 0 0,fee x p 0 C 0 0 0,fee x p 0 0 0 0 0).
Definition improve(a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a(snd(snd t))))WordPipeline.optimized)in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Fixpoint rates(n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) |Datatypes.S k=>improve(rates k)end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a(snd(snd t))))WordPipeline.optimized).
Definition premium(d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0)end|None=>(8192,8192,8192)end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t)in supported p&& (bool_decide(pair premium p=premium(Some(fst t)))) &&
checked premium p C 0 0 0 0&&checked premium p 0 C 0 0 0&&checked premium p 0 0 0 0 0.
Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque final_table.
End Qdrl.

Module Qdrm.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrl.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Definition short(z:option(wordSem.result a)):=match z with
|Some(wordSem.Break n)|Some(wordSem.Continue n)=>n=0|_=>True end.
Definition due(nr ex co br post:N) (r:option(wordSem.result a)):=match r with
|None=>post|Some(wordSem.Exception _ _)=>ex
|Some(wordSem.Result _ _)=>nr|Some(wordSem.Break _)=>br|Some(wordSem.Continue _)=>co
|_=>0 end.
Definition paid ac p s nr ex co br post:Prop:=
exists k,Yt0 k ac(p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) ->short r/\
2*k+due nr ex co br post r+wordSem.clock u<=fee premium p nr ex co br post+wordSem.clock s.
Variables nr ex co br:N.
Lemma seq_paid ac p q s post:
paid ac p s nr ex co br(fee premium q nr ex co br post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u nr ex co br post) ->
paid ac(wordLang.Seq p q)s nr ex co br post.
Proof.
intros(k&B&L)H.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- exists(YalB p s k(fun _=>0));split.
+apply sequence_simulation;[exact B|intros ? X;congruence].
+specialize(L _ _ eq_refl);unfold YalB;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as<- <-.
cbn[fee];destruct z;cbn[due]in*;intuition lia.
- destruct(H _ eq_refl)as(j&D&J).
exists(YalB p s k(fun _=>j));split.
+apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as<-;exact D].
+specialize(L _ _ eq_refl);unfold YalB;rewrite E;cbn[fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn[fee due]in*;intuition lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s nr ex co br post ->paid ac q s nr ex co br post ->paid ac(wordLang.If cmp reg ri p q)s nr ex co br post.
Proof.
intros(k&B&L)(j&D&J).
exists(YalC cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold YalC;rewrite wordSem.evaluate_eqn in R;cbn[wordSem.evaluate_body]in R;cbn[fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as<- _;cbn[due short];split;[exact Logic.I|lia]].
- specialize(L _ _ R);intuition lia.
- specialize(J _ _ R);intuition lia.
Qed.
End Credit.
End Qdrm.

Module Qdrn.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition shift d s:=wordSem.set_clock(wordSem.clock s+d)(wordSem.set_code book s).
Definition good(r:option(wordSem.result 64)):=r<>Some wordSem.Error/\r<>Some wordSem.TimeOut.
Definition track ac p s r u d b:=forall pad,
wordSem.evaluate(p,shift(d+pad)s)=(r,shift pad u) /\ Yt0 b ac(p,shift(d+pad)s).
Definition paid ac l p s nr ex co br post:Prop:=
forall r u,wordSem.evaluate(p,s)=(r,u) ->good r ->short r/\
exists d b,track ac(mark l p)s r u d b/\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=fee(2*N.of_nat l)premium p nr ex co br post+wordSem.clock s.
Lemma sequence ac p q s u v r d b e j:
track ac p s None u d b ->track ac q u r v e j ->
track ac(wordLang.Seq p q)s r v(d+e) (b+j).
Proof.
intros P Q pad;rewrite<-N.add_assoc;destruct(P(e+pad))as[A B];destruct(Q pad)as[D E].
split;[rewrite wev_seq,A;exact D|].
pose proof(sequence_simulation ac p q(shift(d+(e+pad))s)b(fun _=>j)B)as S.
unfold YalB in S;rewrite A in S;apply S;intros x H;injection H as<-;exact E.
Qed.
Lemma prefix ac p s u r d b n:track ac p s r u d b ->
track ac(wticks n p)s r u(N.of_nat n+d)b.
Proof.
intros T;induction n;[exact T|]. rewrite Nat2N.inj_succ.
replace(N.succ(N.of_nat n)+d)with(1+(N.of_nat n+d))by lia.
change b with(0+b). cbn[wticks];eapply sequence;[|exact IHn].
intro pad;split;[|apply YhtX]. rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body].
assert(Z:wordSem.clock(shift(1+pad)s)<>0)by(change(wordSem.clock s+(1+pad)<>0);lia).
rewrite(proj2(N.eqb_neq _ _)Z). unfold shift,wordSem.dec_clock;ws_fields.
replace(wordSem.clock s+(1+pad)-1)with(wordSem.clock s+pad)by lia;reflexivity.
Qed.
Variables nr ex co br post:N.
Lemma seq_paid ac l p q s:
paid ac l p s nr ex co br(fee(2*N.of_nat l)premium q nr ex co br post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac l q u nr ex co br post) ->
paid ac l(wordLang.Seq p q)s nr ex co br post.
Proof.
intros P Q r v R G;rewrite wev_seq in R.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- injection R as<- <-;destruct(P _ _ E G)as[H[d[b[T L]]]];split;[assumption|].
exists d,b;split;[|destruct z;exact L].
intro pad;destruct(T pad)as[A B];cbn[mark];split;[rewrite wev_seq,A;reflexivity|].
pose proof(sequence_simulation ac(mark l p)(mark l q)(shift(d+pad)s)b(fun _=>0)B)as S.
unfold YalB in S;rewrite A in S;apply S;intros;congruence.
- destruct(P _ _ E ltac:(split;discriminate))as[_[d[b[T L]]]].
destruct(Q _ eq_refl _ _ R G)as[H[e[j[U V]]]];split;[assumption|].
exists(d+e),(b+j);split;[exact(sequence _ _ _ _ _ _ _ _ _ _ _ T U)|cbn[fee due]in*;lia].
Qed.
End Credit.
End Qdrn.

Module Qdro.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma YlnN nm s x d:wordSem.cut_state nm s=Some x ->
wordSem.cut_state nm(shift d s)=Some(shift d x).
Proof.
unfold wordSem.cut_state. change(wordSem.locals(shift d s))with(wordSem.locals s).
destruct(wordSem.cut_env _ _);[intros[= <-];reflexivity|discriminate].
Qed.
Lemma YlnO s d:wordSem.clock s<>0 ->
wordSem.dec_clock(shift d s)=shift d(wordSem.dec_clock s).
Proof.
intro H;unfold shift,wordSem.dec_clock;ws_fields.
replace(wordSem.clock s+d-1)with(wordSem.clock s-1+d)by lia;reflexivity.
Qed.
Lemma YlnP ac names p en s x r u b j:
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
Yt0 b ac(p,x) ->
(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
Yt0 j ac(wordLang.Loop names p en,wordSem.dec_clock u)) ->
Yt0(b+if wordSem.cont_loop r then if wordSem.clock u=?0 then 0 else j else 0)
ac(wordLang.Loop names p en,s).
Proof.
intros X U B J;pose proof(loop_step ac names p en s(fun _=>b)(fun _=>j))as H.
unfold YalD in H;rewrite X in H;cbn beta iota in H;rewrite U in H.
apply H.
- intros y Y;injection Y as<-;exact B.
- intros y q v Y V;injection Y as<-;rewrite U in V;injection V as<- <-;exact J.
Qed.
Lemma another ac names p en s x r u z v d b e j:
wordSem.cut_state(names,LN)s=Some x ->track ac p x r u d b ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
track ac(wordLang.Loop names p en)(wordSem.dec_clock u)z v e j ->
track ac(wordLang.Loop names p en)s z v(d+e)(b+j).
Proof.
intros X T R N J pad;rewrite<-N.add_assoc.
destruct(T(e+pad))as[A B];destruct(J pad)as[E F1].
pose proof(YlnN _ _ _(d+(e+pad))X)as Y.
assert(Z:(wordSem.clock(shift(e+pad)u)=?0)=false)by(apply N.eqb_neq;change(wordSem.clock u+(e+pad)<>0);lia).
split.
- rewrite wev_loop,Y,A,R,Z,YlnO by exact N;exact E.
- pose proof(YlnP ac names p en _ _ _ _ b j Y A B)as K;rewrite R,Z in K.
apply K;intros;rewrite YlnO by exact N;exact F1.
Qed.
Lemma last ac names p en s x r u z v d b:
wordSem.cut_state(names,LN)s=Some x ->track ac p x r u d b ->wordSem.cont_loop r=false ->
(if bool_decide(r=Some(wordSem.Break 0))then wordSem.cut_state(en,LN)u=Some v/\z=None
else v=u/\ z=wordSem.exit_loop r) ->
track ac(wordLang.Loop names p en)s z v d b.
Proof.
intros X T R End0 pad;destruct(T pad)as[A B].
pose proof(YlnN _ _ _(d+pad)X)as Y.
split.
- rewrite wev_loop,Y,A,R. destruct(bool_decide _)eqn:D;destruct End0 as[L ->].
+rewrite(YlnN _ _ _ pad L);reflexivity.
+now rewrite L.
- pose proof(YlnP ac names p en _ _ _ _ b 0 Y A B)as K;rewrite R,N.add_0_r in K;apply K;discriminate.
Qed.
End Credit.
End Qdro.

Module Qdrp.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdro.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition YlnQ l(ret:option(list N*(wordLang.cutsets*(wordLang.prog 64*(N*N))))) :=
match ret with None=>None|Some(v,(a,(q,b)))=>Some(v,(a,(mark l q,b)))end.
Definition YlnR l(h:option(N*(wordLang.prog 64*(N*N)))) :=
match h with None=>None|Some(v,(q,b))=>Some(v,(mark l q,b))end.
Lemma YlnS l ret dest args h:
supported(wordLang.Call ret dest args h:wordLang.prog 64)=true ->
mark l(wordLang.Call ret dest args h)=wordLang.Call(YlnQ l ret)dest args(YlnR l h).
Proof. destruct ret as[[v[a[q b]]]|];[reflexivity|destruct h,dest;first[reflexivity|discriminate]]. Qed.
Lemma YlnT ret dest args h s z v:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->good z ->
wordSem.clock s<>0/\ exists p x r u,call_child ret dest args h s=Some(p,x) /\
wordSem.evaluate(p,x)=(r,u) /\ good r.
Proof.
intros E[G T];wev E;unfold call_child.
destruct(wordSem.get_vars args s);[|injection E as<- _;contradiction].
destruct(wordSem.bad_dest_args dest args);[injection E as<- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[p sz]]|];[|injection E as<- _;contradiction].
destruct ret as[[vs[live[q[a b]]]]|].
- destruct(_||_)%bool;[injection E as<- _;contradiction|].
destruct(wordSem.cut_envs _ _);[|injection E as<- _;contradiction].
destruct(wordSem.clock s=?0)eqn:Z;[injection E as<- _;contradiction|].
split;[now apply N.eqb_neq|]. rewrite wordSem.fix_clock_evaluate in E.
match type of E with context[wordSem.evaluate(?a,?x)]=>destruct(wordSem.evaluate(a,x))as[r u]eqn:R;exists a,x,r,u end.
split;[reflexivity|];split;[exact R|];split;intro X;subst r;injection E as<- _;contradiction.
- destruct(bool_decide _);[|injection E as<- _;contradiction].
destruct(wordSem.clock s=?0)eqn:Z;[injection E as<- _;contradiction|].
split;[now apply N.eqb_neq|]. match type of E with context[wordSem.evaluate(?a,?x)]=>destruct(wordSem.evaluate(a,x))as[r u]eqn:R;exists a,x,r,u end.
split;[reflexivity|];split;[exact R|];split;intro X;subst r;injection E as<- _;contradiction.
Qed.
Lemma YlnU s d:wordSem.pop_env(shift d s)=option_map(shift d)(wordSem.pop_env s).
Proof.
unfold wordSem.pop_env;change(wordSem.stack(shift d s))with(wordSem.stack s).
destruct(wordSem.stack s)as[|[m a b[[n k]|]]xs];reflexivity.
Qed.
Lemma YlnV l h es ys sz s d:wordSem.clock s<>0 ->
wordSem.call_env ys sz(wordSem.push_env es(YlnR l h)(wordSem.dec_clock(shift d s)))=
shift d(wordSem.call_env ys sz(wordSem.push_env es h(wordSem.dec_clock s))).
Proof.
intro Z;rewrite YlnO by exact Z.
destruct h as[[v[q[a b]]]|];cbn[YlnR];unfold wordSem.push_env;
change(wordSem.permute(shift d(wordSem.dec_clock s)))with(wordSem.permute(wordSem.dec_clock s));
destruct(wordSem.env_to_list _ _);reflexivity.
Qed.
End Credit.
End Qdrp.

Module Qdrq.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdrp Qdro.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma YlnW i xs ss ys p sz:
wordSem.find_code(Some i)xs(fromAList measured_words)ss=Some(ys,(p,sz)) ->
wordSem.find_code(Some i)xs book ss=Some(ys,(tag i p,sz)).
Proof.
unfold wordSem.find_code;destruct(lookup i(fromAList measured_words))as[[k q]|]eqn:E;[|discriminate].
rewrite(YlnD _ _ _ E);destruct(LENGTH xs=?k);[intros[= <- <- <-];reflexivity|discriminate].
Qed.
Lemma YlnX args d s:wordSem.get_vars args(shift d s)=wordSem.get_vars args s.
Proof. induction args;[reflexivity|cbn[wordSem.get_vars];rewrite IHargs;reflexivity]. Qed.
Lemma YlnY l ret i args h s p x d:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
call_child ret(Some i)args h s=Some(p,x) ->
call_child(YlnQ l ret)(Some i)args(YlnR l h)(shift d s)=Some(tag i p,shift d x).
Proof.
intros M Z E;unfold call_child in*.
rewrite YlnX.
destruct(wordSem.get_vars args s)as[xs|];[|discriminate].
change(wordSem.code(shift d s))with book.
change(wordSem.state_stack_size(shift d s))with(wordSem.state_stack_size s).
rewrite M in E.
destruct(wordSem.find_code _ _ _ _)as[[ys[q sz]]|]eqn:K;[|discriminate].
pose proof(YlnW _ _ _ _ _ _ K)as U.
destruct ret as[[vs[live[a[b g]]]]|];cbn[YlnQ wordSem.add_ret_loc]in U|-*;rewrite U.
- change(wordSem.locals(shift d s))with(wordSem.locals s);destruct(wordSem.cut_envs _ _);[|discriminate].
injection E as<- <-;rewrite YlnV by exact Z;reflexivity.
- injection E as<- <-;rewrite YlnO by exact Z;reflexivity.
Qed.
Lemma YlnZ l ret h r u d:
YHB(YlnQ l ret)(YlnR l h)r(shift d u)=
option_map(fun '(q,y)=>(mark l q,shift d y))(YHB ret h r u).
Proof.
destruct ret as[[vs[live[q lab]]]|],h as[[v[b labs]]|],r as[[| | | | | | |]|];
cbn[YlnQ YlnR YHB];try reflexivity;
rewrite YlnU;destruct(wordSem.pop_env u);reflexivity.
Qed.
End Credit.
End Qdrq.

Module Qdrr.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdrp Qdro Qdrq.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma step_call l ret i args h s p x r u z v d e pad:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
call_child ret(Some i)args h s=Some(p,x) ->
wordSem.evaluate(p,x)=(r,u) ->
wordSem.evaluate(tag i p,shift d x)=(r,shift e u) ->
wordSem.evaluate(wordLang.Call ret(Some i)args h,s)=(z,v) ->good z ->
(YHB ret h r u=None ->e=pad) ->
(forall q y,YHB ret h r u=Some(q,y) ->
wordSem.evaluate(mark l q,shift e y)=(z,shift pad v)) ->
wordSem.evaluate(wordLang.Call(YlnQ l ret)(Some i)args(YlnR l h),shift d s)=(z,shift pad v).
Proof.
intros M Z X E E1 P[G _]Eq K;unfold call_child in X;wev P;rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body].
rewrite YlnX. destruct(wordSem.get_vars args s)as[xs|];[|discriminate].
destruct(wordSem.bad_dest_args _ _);[injection P as<- _;contradiction|].
rewrite M in P,X.
destruct(wordSem.find_code _ _ _ _)as[[ys[q sz]]|]eqn:Y;[|discriminate].
pose proof(YlnW _ _ _ _ _ _ Y)as U.
change(wordSem.code(shift d s))with book.
change(wordSem.state_stack_size(shift d s))with(wordSem.state_stack_size s).
assert(Z1:(wordSem.clock(shift d s)=?0)=false)by(apply N.eqb_neq;change(wordSem.clock s+d<>0);lia).
destruct ret as[[vs[live[a[b g]]]]|];cbn[YlnQ wordSem.add_ret_loc]in U|-*;rewrite U.
- destruct(_||_)%bool;[injection P as<- _;contradiction|].
change(wordSem.locals(shift d s))with(wordSem.locals s).
destruct(wordSem.cut_envs _ _)as[envs|];[|discriminate].
injection X as<- <-.
rewrite(proj2(N.eqb_neq _ _)Z),wordSem.fix_clock_evaluate,E in P.
rewrite Z1,wordSem.fix_clock_evaluate,YlnV by exact Z;rewrite E1.
destruct r as[[loc vals|loc val| | | | | |]|];try solve[rewrite(Eq eq_refl);injection P as<- <-;first[contradiction|reflexivity]].
+destruct(_||_)%bool;[injection P as<- _;contradiction|].
rewrite YlnU;cbn[YHB]in K;destruct(wordSem.pop_env u)as[y|];[|injection P as<- _;contradiction].
cbn[option_map];change(wordSem.locals(shift e y))with(wordSem.locals y).
destruct(bool_decide _);[exact(K _ _ eq_refl)|injection P as<- _;contradiction].
+destruct h as[[hv[handler[lab1 lab2]]]|];[|rewrite(Eq eq_refl);injection P as<- <-;reflexivity].
cbn[YlnR];destruct(negb _);[injection P as<- _;contradiction|].
change(wordSem.locals(shift e u))with(wordSem.locals u).
destruct(bool_decide _);[exact(K _ _ eq_refl)|injection P as<- _;contradiction].
- destruct(bool_decide(h=None))eqn:H;[|injection P as<- _;contradiction].
apply bool_decide_spec in H;subst h;cbn[YlnR];rewrite bool_decide_eq_true_2 by reflexivity.
injection X as<- <-.
rewrite(proj2(N.eqb_neq _ _)Z),E in P.
rewrite Z1,YlnO by exact Z.
change(wordSem.call_env ys sz(shift d(wordSem.dec_clock s)))with(shift d(wordSem.call_env ys sz(wordSem.dec_clock s))).
rewrite E1,(Eq eq_refl).
destruct(wordSem.bad_fun_return r);injection P as<- <-;first[contradiction|reflexivity].
Qed.
End Credit.
End Qdrr.

Module Qdrs.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdrp Qdro Qdrq Qdrr.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma Ylna ac l ret i args h s p x r u z v d b e j:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
supported(wordLang.Call ret(Some i)args h)=true ->
call_child ret(Some i)args h s=Some(p,x) ->
wordSem.evaluate(p,x)=(r,u) ->track ac(tag i p)x r u d b ->
wordSem.evaluate(wordLang.Call ret(Some i)args h,s)=(z,v) ->good z ->
(YHB ret h r u=None ->e=0) ->
(forall q y,YHB ret h r u=Some(q,y) ->track ac(mark l q)y z v e j) ->
track ac(mark l(wordLang.Call ret(Some i)args h))s z v(d+e)(b+j).
Proof.
intros M Z S X E T P G Eq K pad;rewrite YlnS by exact S;rewrite<-N.add_assoc.
destruct(T(e+pad))as[A B].
split.
- eapply step_call;[exact M|exact Z|exact X|exact E|exact A|exact P|exact G| |].
+intro H;now rewrite(Eq H).
+intros q y H;exact(proj1(K q y H pad)).
- pose proof(YlnY l _ _ _ _ _ _ _(d+(e+pad))M Z X)as U.
apply YalJ.
+intros q y F1 _;rewrite U in F1;injection F1 as<- <-;exact B.
+intros q y r1 u1 w t F1 _ F2 F3;rewrite U in F1;injection F1 as<- <-.
rewrite A in F2;injection F2 as<- <-;rewrite YlnZ in F3.
destruct(YHB ret h r u)as[[w1 t1]|]eqn:Y;[|discriminate].
injection F3 as<- <-;exact(proj2(K _ _ eq_refl pad)).
Qed.
End Credit.
End Qdrs.

Module Qdrt.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrl Qdrm.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types(s x u y:wordSem.state a(N*c)F) (p q:wordLang.prog a).
Variables nr ex co br post:N.
Lemma call_path_credit ret dest args h s p x r u z v:
call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match YHB ret h r u with
|None=>v=u/\ short z/\ due nr ex co br post z<=
match r with
|Some(wordSem.Result _ _)=>match ret with None=>nr|Some _=>0 end
|Some(wordSem.Exception _ _)=>match ret,h with Some _,Some _=>0|_,_=>ex end
|_=>0 end
|Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct(wordSem.get_vars args s)as[xs|]; [|discriminate C0].
destruct(wordSem.bad_dest_args dest args); [injection parent as<- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[q ss]]|]; [|discriminate C0].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_||_)%bool; [injection parent as<- _;contradiction|].
destruct(wordSem.cut_envs live(wordSem.locals s))as[envs|]; [|discriminate C0].
injection C0 as<- <-. rewrite(proj2(N.eqb_neq _ _)nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as[[loc vals|loc val| | | | | |]|];cbn[YHB];try(injection parent as<- <-;first[contradiction|repeat split;try reflexivity;exact Logic.I]).
+destruct(_||_)%bool; [injection parent as<- _;contradiction|].
destruct(wordSem.pop_env u)as[y|]; [|injection parent as<- _;contradiction].
destruct(bool_decide _); [exact parent|injection parent as<- _;contradiction].
+destruct h as[[hv[handler[lab1 lab2]]]|]; [|injection parent as<- <-;repeat split;try reflexivity;exact Logic.I].
destruct(negb _); [injection parent as<- _;contradiction|].
destruct(bool_decide _); [exact parent|injection parent as<- _;contradiction].
- injection C0 as<- <-. destruct(bool_decide _); [|injection parent as<- _;contradiction].
rewrite(proj2(N.eqb_neq _ _)nz),body in parent.
destruct r as[[| | | | | | |]|];injection parent as<- <-;try contradiction;repeat split;try reflexivity;exact Logic.I.
Qed.

Lemma miss ret dest args h s z v:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/call_child ret dest args h s=None) ->short z/\ due nr ex co br post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct(wordSem.get_vars args s);[|injection R as<- _;split;[exact Logic.I|reflexivity]].
destruct(wordSem.bad_dest_args dest args);[injection R as<- _;split;[exact Logic.I|reflexivity]|].
destruct(wordSem.find_code _ _ _)as[[ys[q ss]]|];[|injection R as<- _;split;[exact Logic.I|reflexivity]].
destruct ret as[[vs[live[ret[l1 l2]]]]|].
- destruct(_||_)%bool;[injection R as<- _;split;[exact Logic.I|reflexivity]|].
destruct(wordSem.cut_envs live(wordSem.locals s));[|injection R as<- _;split;[exact Logic.I|reflexivity]].
destruct A as[Z|Z];[rewrite Z in R;injection R as<- _;split;[exact Logic.I|reflexivity]|discriminate].
- destruct(bool_decide _);[|injection R as<- _;split;[exact Logic.I|reflexivity]].
destruct A as[Z|Z];[rewrite Z in R;injection R as<- _;split;[exact Logic.I|reflexivity]|discriminate].
Qed.
End Credit.
End Qdrt.

Module Qdru.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdrp Qdro Qdrq Qdrs Qdrt.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition Ylnb(d:option N) (r:option(wordSem.result 64)) (b c:N) :=
match r with
|Some(wordSem.Result _ _)=>b+C<=fst(fst(premium d))+c
|Some(wordSem.Exception _ _)=>b+C<=snd(fst(premium d))+c
|_=>b<=snd(premium d)+c end.
Lemma Ylnc ac p x i r u:
pair premium i p=premium(Some i) ->
paid ac(rounds i)p x(C+2*levy i)0 0 0 0 ->paid ac(rounds i)p x 0(C+2*levy i)0 0 0 ->paid ac(rounds i)p x 0 0 0 0 0 ->
wordSem.evaluate(p,x)=(r,u) ->good r ->
exists d k,track ac(tag i p)x r u d k/\ Ylnb(Some i)r(2*(d+k)+wordSem.clock u) (wordSem.clock x).
Proof.
intros P A B D E G.
destruct(A _ _ E G)as[_[a1[k1[T1 L1]]]];destruct(B _ _ E G)as[_[a2[k2[T2 L2]]]];destruct(D _ _ E G)as[_[a3[k3[T3 L3]]]].
unfold Ylnb;rewrite<-P;unfold pair;rewrite YlnC.
destruct r as[[| | | | | | |]|];cbn[due fst snd]in*.
1:exists(N.of_nat(N.to_nat(levy i))+a1),k1;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
1:exists(N.of_nat(N.to_nat(levy i))+a2),k2;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
all:exists(N.of_nat(N.to_nat(levy i))+a3),k3;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
Qed.
Variable l:nat.
Variables nr ex co br post:N.
Lemma cont_fee ret dest args h r u q y b ck:
YHB ret h r u=Some(q,y) ->Ylnb dest r b ck ->
b+fee(2*N.of_nat l)premium q nr ex co br post<=fee(2*N.of_nat l)premium(wordLang.Call ret dest args h)nr ex co br post+1+ck.
Proof.
unfold YHB. destruct ret as[[vs[live[k labels]]]|],r as[[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros[= <- _];cbn[fee Ylnb];unfold charge;lia.
- destruct h as[[v[p lab]]|];[|discriminate];intros[= <- _];cbn[fee Ylnb];unfold charge;lia.
Qed.
Lemma paid_call ac ret i args h s:
wordSem.code s=fromAList measured_words ->supported(wordLang.Call ret(Some i)args h)=true ->
(forall p x r u,call_child ret(Some i)args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->good r ->
exists d k,track ac(tag i p)x r u d k/\ Ylnb(Some i)r(2*(d+k)+wordSem.clock u) (wordSem.clock x)) ->
(forall p x r u q y,call_child ret(Some i)args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->YHB ret h r u=Some(q,y) ->paid ac l q y nr ex co br post) ->
paid ac l(wordLang.Call ret(Some i)args h)s nr ex co br post.
Proof.
intros M S Body Next z v D G.
destruct(YlnT _ _ _ _ _ _ _ D G)as[NZ[p[x[r[u[X[U H]]]]]]].
destruct(Body _ _ _ _ X NZ U H)as[d[k[K L]]].
pose proof(proj1(proj2(YalG _ _ _ _ _ _ _ X)))as T.
pose proof(call_path_credit nr ex co br post _ _ _ _ _ _ _ _ _ _ _ X NZ U D(proj1 G))as Path.
destruct(YHB ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ X NZ U Y _ _ Path G)as[Sh[e[j[J B]]]].
split;[exact Sh|];exists(d+e),(k+j);split.
+eapply Ylna;[exact M|exact NZ|exact S|exact X|exact U|exact K|exact D|exact G|congruence|].
intros q1 y1 E;rewrite Y in E;injection E as<- <-;exact J.
+pose proof(proj2(YalH _ _ _ _ _ _ Y)).
pose proof(cont_fee ret(Some i)args h r u q y _ _ Y L);lia.
- destruct Path as[-> [Sh Le]];split;[exact Sh|];exists(d+0),(k+0);split.
+eapply Ylna;[exact M|exact NZ|exact S|exact X|exact U|exact K|exact D|exact G|auto|congruence].
+destruct ret as[[vs[live[pr labels]]]|];destruct r as[[| | | | | | |]|];cbn[fee Ylnb]in*;unfold charge;try lia;destruct h as[[v0[p0 lab]]|];lia.
Qed.
End Credit.
End Qdru.

Module Qdrv.
 
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import list_to_set.
Import lastn.
Import option pair.
Import combin.
Import words byte.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import mlstring.
Import ffi.
Import asm.
Import reg_alloc.
Import backend_common stackLang wordLang word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove word_to_word.
Import wordSem wordConvs.
Import consts consts_with clock dec_clock code permute_swap stack_swap.
Import word_simpProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof.
Open Scope N_scope.

Import word_to_wordProof.

Import Qa4R QdrY Qdr3.
Section Marks.
Context {c F:Type}.
Implicit Types(s t:state 64(N*c)F) (p:prog 64).
Lemma Ylnd:domain(fromAList measured_words)=domain book.
Proof.
apply set_ext;intro i;rewrite !domain_lookup;unfold book,stamped;rewrite !lookup_fromAList.
generalize measured_words;induction l as[|[j[n q]]l IH];[reflexivity|].
cbn[List.map ALOOKUP];destruct(decide(j=i));[split;intros;eexists;reflexivity|auto].
Qed.
Ltac cs_const:=
unfold set_var,set_vars,unset_var,set_store,flush_state,dec_clock,set_fp_var in*;
cbn[code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer
set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];
first[reflexivity
|match goal with
|E:inst _ _=SOME _|- _=>pose proof(inst_const_full _ _ _ E)
|E:mem_store _ _ _=SOME _|- _=>pose proof(mem_store_const _ _ _ _ E)
|E:jump_exc _=SOME _|- _=>pose proof(jump_exc_const _ _ _ E)
|E:alloc _ _ _=_|- _=>pose proof(alloc_code_gc_fun_const _ _ _ _ _ E)
|E:share_inst _ _ _ _=_|- _=>pose proof(share_inst_const _ _ _ _ _ _ E)
end;tauto].

Lemma Ylne p s r t b:Yal8 p=Some b ->code s=fromAList measured_words ->
evaluate(p,s)=(r,t) ->evaluate(p,set_code book s)=(r,set_code book t).
Proof.
intros P Code E;rewrite<-QdrK.tgo_self.
destruct p;try discriminate P;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
autorewrite with tgo_db;
repeat match goal with
|H:context[match ?x with _=>_ end] |- _=>
lazymatch x with context[match _ with _=>_ end]=>fail|_=>let X:=fresh in destruct x eqn:X;cbn[PAIR_MAP OPTION_MAP I]in*;autorewrite with tgo_db end
end;try solve[injection E as<- <-;rewrite ?QdrK.tgo_self;reflexivity].
4,5:rewrite<-Ylnd,<-Code;repeat match goal with H:classical_dec _=_|- _=>rewrite H end;injection E as<- <-;reflexivity.
4:rewrite E;change((r,tgo(compile s)book(compile_oracle s)t)=(r,set_code book t)).
all:try injection E as<- <-.
all:match goal with|-context[tgo _ _ _ ?y]=>assert(A:compile y=compile s)by cs_const;
assert(B:compile_oracle y=compile_oracle s)by cs_const;rewrite<-A,<-B,QdrK.tgo_self;reflexivity end.

Qed.
End Marks.
End Qdrv.

Module Qdrw.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn.
Import clock.
Import Qdrv.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Definition toll p b:=match p with wordLang.Tick=>0|_=>b end.
Lemma Ylnf p b s l nr ex co br post:Yal8 p=Some b ->supported p=true ->
forall r t,wordSem.evaluate(p,s)=(r,t) ->short r/\
2*toll p b+due nr ex co br post r+wordSem.clock t<=fee l premium p nr ex co br post+wordSem.clock s.
Proof.
intros P S;destruct p;try discriminate P;cbn[toll];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as<-;cbn[fee];cbn[supported]in S;try apply N.eqb_eq in S;wev E.
all:repeat match type of E with
|context[if ?d then _ else _]=>destruct d eqn:?
|context[match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as<- _;cbn[due short];intuition lia].
all:try solve[injection E as<- <-;cbn[due short];split;[auto|];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as<- <-;cbn[due short];split;[auto|];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
|context[if ?d then _ else _]=>destruct d eqn:?
|context[match ?v with _=>_ end]=>destruct v eqn:?
|context[wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
|context[wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
|context[wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
|context[wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as<- _;cbn[due short];intuition lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due short];intuition lia.
Qed.

Lemma basic_paid ac l p b s nr ex co br post:Yal8 p=Some b ->supported p=true ->
wordSem.code s=fromAList measured_words ->paid ac l p s nr ex co br post.
Proof.
intros P S D r t E G.
destruct(Ylnf _ _ _(2*N.of_nat l)nr ex co br post P S _ _ E)as[H L].
split;[exact H|];exists 0,(toll p b);split;[|exact L].
intros pad. assert(M:mark l p=p)by(destruct p;try discriminate;reflexivity).
rewrite M;split.
- exact(evaluate_add_clock pad p(wordSem.set_code book s)r(wordSem.set_code book t)
(conj(Ylne _ _ _ _ _ P D E)(proj2 G))).
- destruct p;try discriminate P;try apply YhtX;apply YalA;exact P.
Qed.
End Credit.
End Qdrw.

Module Qdrx.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdro.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma loop_paid ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in let h:=v+inner a-1 in
fee a premium p nr ex h post h<=v ->
(forall x,wordSem.cut_state(names,LN)s=Some x ->paid ac l p x nr ex h post h) ->
(forall x r u,wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac l(wordLang.Loop names p en) (wordSem.dec_clock u)nr ex co br post) ->
paid ac l(wordLang.Loop names p en)s nr ex co br post.
Proof.
intros a v h P B H z y Run G;rewrite wev_loop in Run.
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X;[|injection Run as<- _;exfalso;apply(proj1 G);reflexivity].
destruct(wordSem.evaluate(p,x))as[r u]eqn:E.
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as<- _;destruct G;contradiction).
destruct(B _ eq_refl _ _ E G1)as[Sh[d[b[T L]]]].
pose proof(prefix _ _ _ _ _ _ _(lcount l)T)as A.
assert(Min:2*N.of_nat(lcount l)<=inner a/\ inner a<=a).
{ unfold lcount,inner,a;
destruct(Nat.eqb l 36||Nat.eqb l 34)%bool eqn:Badge;
destruct((2*N.of_nat l=?68) || (2*N.of_nat l=?72))%bool eqn:Dial;
repeat rewrite Bool.orb_true_iff in*;repeat rewrite Bool.orb_false_iff in*;
repeat rewrite Nat.eqb_eq in*;repeat rewrite Nat.eqb_neq in*;
repeat rewrite N.eqb_eq in*;repeat rewrite N.eqb_neq in*;lia. }
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx.
change(2*(d+b)+due nr ex h post h r+wordSem.clock u<=fee a premium p nr ex h post h+wordSem.clock x)in L.
cbn[mark fee];fold a v.
destruct(wordSem.cont_loop r)eqn:Cont.
- destruct(wordSem.clock u=?0)eqn:Z;[injection Run as<- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
destruct(H _ _ _ eq_refl E Cont Z _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat(lcount l)+d+e),(b+j);split.
+exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A Cont Z U).
+assert(Q:due nr ex h post h r=h)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
cbn[fee]in V;fold a v in V;change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;
unfold h,a in*;lia.
- destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
+apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as<- _;exfalso;apply(proj1 G);reflexivity].
injection Run as<- <-;split;[exact Logic.I|];exists(N.of_nat(lcount l)+d),b;split.
*eapply Qdro.last;[exact X|exact A|exact Cont|];cbn;auto.
*pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in*;unfold a in*;lia.
+injection Run as<- <-.
assert(Q:short(wordSem.exit_loop r) /\due nr ex co br post(wordSem.exit_loop r)=due nr ex h post h r).
{ destruct r as[[| |bn|cn| | | |]|];try discriminate;cbn[short]in Sh;try subst bn;try subst cn;try discriminate;cbn[short due];auto. }
split;[exact(proj1 Q)|];exists(N.of_nat(lcount l)+d),b;split.
*eapply Qdro.last;[exact X|exact A|exact Cont|];rewrite D;auto.
*rewrite(proj2 Q);unfold a in*;lia.
Qed.
End Credit.
End Qdrx.

Module Qdry.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import Qa4Q Qa4T.
Section Branch.
Context {a:N} {c ffi_t:Type}.
Implicit Types(s:wordSem.state a(N*c)ffi_t) (t:stackSem.state a c ffi_t).
Lemma priced_branch left right ac c1 c2 s k f f' lens(T:stackSem.state a c ffi_t)bs n bs1 n1 bs2 n2 q1 q2(b:bool)res s1:
(b=true ->Yt0 left ac(c1,s)) -> (b=false ->Yt0 right ac(c2,s)) ->
wordSem.evaluate(if b then c1 else c2,s) = (res,s1) ->res<>SOME wordSem.Error ->
state_rel ac k f f' s T lens 0 ->
is_true(post_alloc_conventions k c1) ->is_true(post_alloc_conventions k c2) ->
is_true(flat_exp_conventions c1) ->is_true(flat_exp_conventions c2) ->
comp ac false c1(bs,n) (k, (f,f')) = (q1, (bs1,n1)) ->
comp ac false c2(bs1,n1) (k, (f,f')) = (q2, (bs2,n2)) ->
LENGTH(append bs) <=n ->n - LENGTH(append bs) <=LENGTH(bitmaps T) ->
is_true(isPREFIX(append bs2) (DROP(n - LENGTH(append bs)) (bitmaps T))) ->
get_labels q1 SUBSET loc_check(code T) ->get_labels q2 SUBSET loc_check(code T) ->
wordLang.max_var c1<2*f' +2*k ->wordLang.max_var c2<2*f' +2*k ->
exists ck(t1:stackSem.state a c ffi_t)res1,
ck<=(if b then left else right) /\ evaluate(if b then q1 else q2,set_clock(clock T+ck)T) = (res1,t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Proof.
intros IH1 IH2 Hev Hres H Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hb1 Hb2 Hpre Hl1 Hl2 Hm1 Hm2.
pose proof(comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2)as Hp. cbn[FST fst]in Hp.
destruct(comp_IMP_LENGTH _ _ _ _ _ _ _(conj Ec1 Hb1))as[HL1 HE1]. cbn[FST SND fst snd]in HL1,HE1.
destruct b.
- apply(IH1 eq_refl k f f' res s1 T bs n bs1 n1 q1 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp1|]. split; [exact Hf1|].
split; [exact Ec1|]. split; [exact Hb1|]. split; [exact Hb2|].
split; [eapply isPREFIX_TRANS;split;eassumption|]. split; [exact Hl1|exact Hm1].
- apply(IH2 eq_refl k f f' res s1 T bs1 n1 bs2 n2 q2 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp2|]. split; [exact Hf2|].
split; [exact Ec2|]. split; [exact HL1|]. split; [lia|].
split; [rewrite<- HE1;exact Hpre|]. split; [exact Hl2|exact Hm2].
Qed.


Definition choice cmp r ri s:option bool:=
match wordSem.get_var r s,wordSem.get_var_imm ri s with
|Some x,Some y=>wordSem.word_cmp cmp x y
|_,_=>None end.
Lemma branch_simulation ac cmp r1 ri c1 c2 s left right:
(choice cmp r1 ri s=Some true ->Yt0 left ac(c1,s)) -> (choice cmp r1 ri s=Some false ->Yt0 right ac(c2,s)) ->
Yt0(YalC cmp r1 ri s left right)ac(wordLang.If cmp r1 ri c1 c2,s).
Proof.
intros IH1 IH2. goal_intro. unfold YalC.
wev Hev.
destruct(wordSem.get_var r1 s)as[x|]eqn:Ex; [|injection Hev as<- _;congruence].
destruct(wordSem.get_var_imm ri s)as[y|]eqn:Ey; [|injection Hev as<- _;congruence].
destruct(wordSem.word_cmp cmp x y)as[b|]eqn:Ecmp; [|injection Hev as<- _;congruence].
unfold choice in IH1,IH2;rewrite Ex,Ey,Ecmp in IH1,IH2.
pose proof(fun(E:b=true)=>IH1(f_equal(@Some bool)E))as Left.
pose proof(fun(E:b=false)=>IH2(f_equal(@Some bool)E))as Right.
assert(Hevb:wordSem.evaluate(if b then c1 else c2,s) = (res,s1))by(destruct b;exact Hev).
destruct(pac_if _ _ _ _ _ _ Hpac)as(He1&Hei&Hp1&Hp2).
cbn[flat_exp_conventions]in Hflat. apply andb_prop in Hflat as[Hf1 Hf2].
cbn[wordLang.max_var]in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as(Hmr&Hm1&Hm2).
cbn[comp]in Hcomp.
destruct(wReg1 r1(k, (f,f')))as[x1 r']eqn:Ew1.
destruct(comp ac false c1(bs,n) (k, (f,f')))as[q1[bs1 n1]]eqn:Ec1.
destruct(comp ac false c2(bs1,n1) (k, (f,f')))as[q2[bs2 n2]]eqn:Ec2.
assert(Hlab' :forall X:prog a,get_labels X SUBSET loc_check(code t) ->
forall t',is_true(sptree.subspt(code t) (code t')) ->get_labels X SUBSET loc_check(code t'))
by(intros X HX t' Hs z Hz;apply(loc_check_SUBSET _ _ Hs),HX,Hz).
destruct ri as[r|imm].
- destruct(wReg2 r(k, (f,f')))as[x2 nn]eqn:Ew2. injection Hcomp as<- <- <-.
cbn[wordSem.get_var_imm]in Ey.
destruct(evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x)as(T1&E1&Hc1&HT1&HL1&HS1&HB1&HR1&Hr'k&G1);
[split; [exact Ew1|];split; [exact He1|];split; [exact Ex|exact H]|].
destruct(evaluate_wStackLoad_wReg2 ac k f f' r x2 nn s T1 lens y)as(T2&E2&Hc2&HB2&HT2&HL2&HS2&HR2&_&G2);
[split; [exact Ew2|];split; [apply Hei;reflexivity|];split; [exact Ey|exact HT1]|].
rewrite get_labels_wStackLoad in Hlab. cbn[get_labels]in Hlab.
pose proof(evaluate_mono _ _ _ _ E1)as[_ Hcd1]. pose proof(evaluate_mono _ _ _ _ E2)as[_ Hcd2].
edestruct(priced_branch left right ac c1 c2 s k f f' lens T2 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT2 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as(ck&t1&res1&bound&Eq&HR).
+rewrite<- HB2,HB1. exact Hbs2.
+rewrite<- HB2,HB1. exact Hpre.
+apply(Hlab' _(fun x0 Hx0=>Hlab x0(or_introl Hx0))). apply(subspt_trans _ _ _(conj Hcd1 Hcd2)).
+apply(Hlab' _(fun x0 Hx0=>Hlab x0(or_intror Hx0))). apply(subspt_trans _ _ _(conj Hcd1 Hcd2)).
+exact Hm1.
+exact Hm2.
+exists ck,t1,res1. split; [exact bound|]. split; [|exact HR].
rewrite wStackLoad_append, (load_clock _ _ _ _ _ E1), (load_clock _ _ _ _ _ E2),ev_if.
unfold stackSem.get_var in*. stk_fields. rewrite(HR2 r' Hr'k),G1. cbn[get_var_imm]. unfold stackSem.get_var. stk_fields.
rewrite G2,Ecmp. rewrite Hc1,Hc2 in*. destruct b;exact Eq.
- cbn[wordSem.get_var_imm]in Ey. injection Ey as<-.
destruct(valid_imm ac(inr cmp)imm)eqn:Ev;injection Hcomp as<- <- <-.
+destruct(evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x)as(T1&E1&Hc1&HT1&HL1&HS1&HB1&HR1&Hr'k&G1);
[split; [exact Ew1|];split; [exact He1|];split; [exact Ex|exact H]|].
rewrite get_labels_wStackLoad in Hlab. cbn[get_labels]in Hlab.
pose proof(evaluate_mono _ _ _ _ E1)as[_ Hcd1].
edestruct(priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as(ck&t1&res1&bound&Eq&HR).
*rewrite HB1. exact Hbs2.
*rewrite HB1. exact Hpre.
*apply(Hlab' _(fun x0 Hx0=>Hlab x0(or_introl Hx0))). exact Hcd1.
*apply(Hlab' _(fun x0 Hx0=>Hlab x0(or_intror Hx0))). exact Hcd1.
*exact Hm1.
*exact Hm2.
*exists ck,t1,res1. split; [exact bound|]. split; [|exact HR].
rewrite(load_clock _ _ _ _ _ E1),ev_if.
unfold stackSem.get_var in*. stk_fields. rewrite G1. cbn[get_var_imm].
rewrite Ecmp. rewrite Hc1 in*. destruct b;exact Eq.
+cbn[fst]in*.
destruct(evaluate_const_inst ac k f f' s t lens 0 imm H)as(T0&E0&Hc0&HT0&HL0&HS0' &G0).
destruct(evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s T0 lens x)as(T1&E1&Hc1&HT1&HL1&HS1&HB1&HR1&Hr'k&G1);
[split; [exact Ew1|];split; [exact He1|];split; [exact Ex|exact HT0]|].
cbn[get_labels]in Hlab. rewrite get_labels_wStackLoad in Hlab. cbn[get_labels]in Hlab.
pose proof(evaluate_mono _ _ _ _ E0)as[HB0 Hcd0]. pose proof(evaluate_mono _ _ _ _ E1)as[_ Hcd1].
assert(HB0' :bitmaps T0=bitmaps t)by(rewrite ev_inst,inst_const in E0;injection E0 as<-;reflexivity).
edestruct(priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as(ck&t1&res1&bound&Eq&HR).
*rewrite HB1,HB0'. exact Hbs2.
*rewrite HB1,HB0'. exact Hpre.
*apply(Hlab' _(fun x0 Hx0=>Hlab x0(or_intror(or_introl Hx0)))). apply(subspt_trans _ _ _(conj Hcd0 Hcd1)).
*apply(Hlab' _(fun x0 Hx0=>Hlab x0(or_intror(or_intror Hx0)))). apply(subspt_trans _ _ _(conj Hcd0 Hcd1)).
*exact Hm1.
*exact Hm2.
*exists ck,t1,res1. split; [exact bound|]. split; [|exact HR].
rewrite ev_seq,evaluate_const_inst_clock,E0. cbn[PAIR_MAP I FST SND fst snd].
rewrite(load_clock _ _ _ _ _ E1),ev_if.
unfold stackSem.get_var in*. stk_fields. rewrite G1. cbn[get_var_imm]. unfold stackSem.get_var. stk_fields.
pose proof(HR1(k+1)ltac:(lia))as G0'. unfold stackSem.get_var in G0'. rewrite G0',G0.
rewrite Ecmp. rewrite Hc0,Hc1 in*. destruct b;exact Eq.
Qed.

End Branch.
End Qdry.

Module Qdrz.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdry.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).
Lemma if_paid ac l cmp reg ri p q s nr ex co br post:
paid ac l p s nr ex co br post ->paid ac l q s nr ex co br post ->
paid ac l(wordLang.If cmp reg ri p q)s nr ex co br post.
Proof.
intros P Q r u R G;wev R.
destruct(wordSem.get_var reg s)as[x|]eqn:X;[destruct(wordSem.get_var_imm ri s)as[y|]eqn:Y|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|]eqn:Z;
try solve[injection R as<- _;exfalso;apply(proj1 G);reflexivity].
all:first[destruct(P _ _ R G)as[H[d[b[T L]]]]|destruct(Q _ _ R G)as[H[d[b[T L]]]]];
split;[exact H|];exists d,b;split;[|cbn[fee];lia];intro pad;destruct(T pad)as[A B].
all:assert(A1:wordSem.get_var reg(shift(d+pad)s)=Some x)by exact X;
assert(A2:wordSem.get_var_imm ri(shift(d+pad)s)=Some y)by exact Y;
cbn[mark];split;[rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body];rewrite A1,A2,Z;exact A|].
all:pose proof(Qdry.branch_simulation ac cmp reg ri(mark l p)(mark l q)(shift(d+pad)s)b b)as U;
unfold YalC,choice in U;rewrite A1,A2,Z in U;apply U;intro;first[exact B|discriminate].
Qed.
End Credit.
End Qdrz.

Module Qds0.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdru Qdrw Qdrx Qdrz.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition valid(code:num_map(N*wordLang.prog 64)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true/\ pair premium i q=premium(Some i) /\ passes i q(C+2*levy i)0=true/\ passes i q 0(C+2*levy i)=true/\ passes i q 0 0=true.
Lemma rows:valid(fromAList measured_words).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff in H;destruct H as[[[[A B]D]E]G];apply bool_decide_spec in B;tauto.
Qed.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported Yal8]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o0;try discriminate;destruct o as[[vs[live[ret labels]]]|],o1 as[[v[handler[l1 l2]]]|];try discriminate.
all:try apply Bool.andb_true_iff in B as[L R];repeat split;try discriminate;first[apply IH;assumption|exact Logic.I].
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply Bool.andb_true_iff in B as[L R];split;apply IH;assumption.
- apply IH;exact B.
Qed.
Lemma stable p s r u:valid(wordSem.code s) ->supported p=true ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros tab P Run;symmetry;eapply no_install_evaluate_const_code;split;[exact Run|].
split;[apply support_no_install;exact P|].
intros i n q L;apply support_no_install;exact(proj1(tab i n q L)).
Qed.
Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Variable l:nat.
Variables nr ex co br post:N.
Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->checked(2*N.of_nat l)premium(wordLang.Call ret dest args h)nr ex co br post=true ->
YHB ret h r u=Some(q,y) ->supported q=true/\ checked(2*N.of_nat l)premium q nr ex co br post=true.
Proof.
destruct dest;[|destruct ret as[[vs[live[ql labels]]]|];discriminate].
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler lab]]|],r as[[| | | | | | |]|];
cbn[YHB supported checked];try solve[intros;discriminate].
all:repeat match goal with|-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u)end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];apply Bool.andb_true_iff in L;injection E as<- _;tauto.
Qed.
End Credit.
End Qds0.

Module Qds1.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.

Import QdrQ QdrU QdrV QdrW.
Section Count.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Definition counter i s:=wordSem.get_var 2 s=Some(Word(n2w i)).
Lemma counter_known a i s:agrees a s ->knows a i=true ->counter i s.
Proof.
intros A K;unfold knows in K;destruct(read a 2)as[w|]eqn:R;[|discriminate].
apply N.eqb_eq in K;subst i;unfold counter;rewrite n2w_w2n;apply A;exact R.
Qed.
Lemma known_counter i s:counter i s ->agrees(at_round i)s.
Proof.
intros C j w R;unfold at_round,update,read in R;rewrite lookup_insert in R.
destruct(decide(j=2))as[->|N];[injection R as<-;exact C|rewrite lookup_LN in R;discriminate].
Qed.
Lemma cut_counter i s x(names:num_map unit):
lookup 2 names<>None ->counter i s ->wordSem.cut_state(names,LN)s=Some x ->counter i x.
Proof.
intros L H E;unfold wordSem.cut_state,wordSem.cut_env,wordSem.cut_envs,wordSem.cut_names in E.
cbn[FST SND]in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;[|discriminate]end.
injection E as<-;unfold counter,wordSem.get_var in*;change(lookup 2(union(inter(wordSem.locals s)(@LN unit))(inter(wordSem.locals s)names))=Some(Word(n2w i))).
rewrite lookup_union,!lookup_inter,H,lookup_LN;destruct(lookup 2 names);congruence.
Qed.
Lemma counted_iteration names p i s x r u:
ready names p=true ->i<=24 ->counter i s ->
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->
(r=Some(wordSem.Continue 0) /\ i<24/\ counter(i+1)u) \/ (r=Some(wordSem.Break 0) /\ i=24).
Proof.
intros R I C X E NE NT.
unfold ready in R;destruct(lookup 2 names)eqn:L;[|discriminate].
pose proof(known_counter _ _(cut_counter i s x names ltac:(congruence)C X))as A.
rewrite List.forallb_forall in R;specialize(R(N.to_nat i)ltac:(apply List.in_seq;lia)).
rewrite N2Nat.id in R;unfold advances in R.
destruct(follow _ _)as[[[v|]m]|]eqn:T;try discriminate.
destruct(follows _ _ _ _ _ _ _ T A E NE NT)as[->U].
destruct v as[| |[|bn]|[|cn]| | | |];try discriminate.
- right;apply N.eqb_eq in R;auto.
- left;apply Bool.andb_true_iff in R as[B H];apply N.ltb_lt in B;exact(conj eq_refl(conj B(counter_known _ _ _ U H))).
Qed.
End Count.
End Qds1.

Module Qds2.
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import lastn.
Import extra list_to_set.
Import option pair.
Import combin.
Import words byte.
Import lemmas fcp_defs.
Import pred_set.
Import finite_map alist sptree.
Import misc.
Import fromList2.
Import ffi.
Import asm.
Import reg_alloc parmove.

Import backend_common stackLang.

Import word_to_stack.
Import wordConvs.


Import stackSem stackProps.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.basic Galette.cakeml.compiler.backend.proofs.word_to_stackProof.compile_props Galette.cakeml.compiler.backend.proofs.word_to_stackProof.state_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.gc Galette.cakeml.compiler.backend.proofs.word_to_stackProof.stack_rel Galette.cakeml.compiler.backend.proofs.word_to_stackProof.moves Galette.cakeml.compiler.backend.proofs.word_to_stackProof.inst Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_lemmas Galette.cakeml.compiler.backend.proofs.word_to_stackProof.syntax.
Import wordLang(word_loc,Word,Loc).
Import wordSem(stack_frame,StackFrame).
Open Scope N_scope.
Import Qa4R Qa4U Qa4T Qa4S Qa4V Qa4X Qa4Q.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import QcIB.
Import code.
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdro QdrW Qds1.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Definition bounded ac l names p en s nr ex co br post credit:Prop:=
forall r u,wordSem.evaluate(wordLang.Loop names p en,s)=(r,u) ->good r ->short r/\
exists d b,track ac(wordLang.Loop names(wticks 23(mark l p))en)s r u d b/\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=credit+wordSem.clock s.
Lemma rounds_bound ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in
ready names p=true ->fee a premium p nr ex v post v<=v ->
(forall x,wordSem.clock x<=wordSem.clock s ->wordSem.code x=wordSem.code s ->paid ac l p x nr ex v post v) ->
(forall x r u,wordSem.evaluate(p,x)=(r,u) ->wordSem.code x=wordSem.code s ->wordSem.code u=wordSem.code s) ->
counter 0 s ->bounded ac l names p en s nr ex co br post(1150+v).
Proof.
intros a v Ready Price Body Stable C.
assert(H:forall n i st,(N.of_nat n+i=24) ->wordSem.clock st<=wordSem.clock s ->wordSem.code st=wordSem.code s ->
counter i st ->bounded ac l names p en st nr ex co br post(46*(25-i)+v)).
{ induction n as[|n IH];intros i st N L K I z y Run G;rewrite wev_loop in Run.
all:destruct(wordSem.cut_state(names,LN)st)as[x|]eqn:X;[|injection Run as<- _;exfalso;apply(proj1 G);reflexivity];
destruct(wordSem.evaluate(p,x))as[r u]eqn:E;
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as<- _;destruct G;contradiction);
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx;
assert(Kx:wordSem.code x=wordSem.code s)by(rewrite<-K;eapply cut_code;exact X);
destruct(Body x ltac:(lia)Kx _ _ E G1)as[Sh[d[b[T Cost]]]];
pose proof(prefix _ _ _ _ _ _ _ 23%nat T)as A;
change(2*(d+b)+due nr ex v post v r+wordSem.clock u<=fee a premium p nr ex v post v+wordSem.clock x)in Cost;
destruct(counted_iteration names p i st x r u Ready ltac:(lia)I X E(proj1 G1)(proj2 G1))as[(-> &Less&Next)|(-> &Last)];try lia.
all:try solve[
cbn[wordSem.cont_loop]in Run;rewrite bool_decide_eq_true_2 in Run by reflexivity;
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as<- _;exfalso;apply(proj1 G);reflexivity];
injection Run as<- <-;split;[exact Logic.I|];exists(N.of_nat 23+d),b;split;
[eapply Qdro.last;[exact X|exact A|reflexivity|];cbn;auto|
pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in*;lia]].
cbn[wordSem.cont_loop]in Run.
destruct(wordSem.clock u=?0)eqn:Z;[injection Run as<- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
destruct(IH(i+1) (wordSem.dec_clock u)ltac:(lia)ltac:(change(wordSem.clock u-1<=wordSem.clock s);lia)
(Stable _ _ _ E Kx)Next _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat 23+d+e),(b+j);split.
- exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A eq_refl Z U).
- change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;cbn[due]in Cost;lia. }
exact(H 24%nat 0 s eq_refl(N.le_refl _)eq_refl C).
Qed.
End Credit.
End Qds2.
