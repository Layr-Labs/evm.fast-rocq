From Candidate Require Import ProofBatch0016 ProofBatch0119 ProofBatch0171 ProofBatch0015 ProofBatch0000 ProofBatch0001 ProofBatch0017 ProofBatch0007 ProofBatch0120 ProofBatch0006 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0014 ProofBatch0025 ProofBatch0005 ProofBatch0042 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0040 ProofBatch0162 ProofBatch0155 ProofBatch0157 ProofBatch0060 ProofBatch0013 ProofBatch0021 ProofBatch0029 ProofBatch0047 ProofBatch0012 ProofBatch0032 ProofBatch0039 ProofBatch0011 ProofBatch0031 ProofBatch0049 ProofBatch0028 ProofBatch0044 ProofBatch0037 ProofBatch0023 ProofBatch0034 ProofBatch0036 ProofBatch0139 ProofBatch0043 ProofBatch0076 ProofBatch0158 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0054 ProofBatch0051 ProofBatch0085 ProofBatch0067 ProofBatch0112 ProofBatch0105 ProofBatch0093 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0134 ProofBatch0115 ProofBatch0126 ProofBatch0130 ProofBatch0111 ProofBatch0068 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0138 ProofBatch0150 ProofBatch0103 ProofBatch0020 ProofBatch0073 ProofBatch0077 ProofBatch0063 ProofBatch0055 ProofBatch0065 ProofBatch0131 ProofBatch0129 ProofBatch0125 ProofBatch0070 ProofBatch0075 ProofBatch0113 ProofBatch0052 ProofBatch0024 ProofBatch0046 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0053 ProofBatch0071 ProofBatch0038 ProofBatch0018 ProofBatch0050 ProofBatch0022 ProofBatch0026 ProofBatch0061 ProofBatch0045 ProofBatch0091 ProofBatch0132 ProofBatch0089 ProofBatch0041 ProofBatch0140 ProofBatch0118 ProofBatch0059 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0127 ProofBatch0124 ProofBatch0097 ProofBatch0116 ProofBatch0133 ProofBatch0106 ProofBatch0087 ProofBatch0135 ProofBatch0142 ProofBatch0094 ProofBatch0152 ProofBatch0009 ProofBatch0153 ProofBatch0083 ProofBatch0066 ProofBatch0058 ProofBatch0030 ProofBatch0148 ProofBatch0064 ProofBatch0156 ProofBatch0019 ProofBatch0008 ProofBatch0159 ProofBatch0170 ProofBatch0160 ProofBatch0163 ProofBatch0027 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words byte alignment bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend Require backend_common stackLang wordLang word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi stack_rawcall labLang stack_alloc data_to_word word_to_word lab_to_target wordConvs.
From Galette.cakeml.compiler.backend.semantics Require wordConvs wordSem stackSem stackProps labSem targetSem labProps backendProps targetProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Compilation Require WordPipeline FrontendCrep FrontendLoops FrontendWords CompilerConfig Stack RawCalls StackAllocation StackRemoval StackNames Sections Frontend FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word panLang pan_simp pan_globals pan_to_crep.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel BaselineArtifactLayout Challenge NatE Observations Parameters SourceOrder SourceAllocation.
From InitE.Guest Require HostMemory GasLimit Ast Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_to_labProof stack_rawcallProof word_gcFunctions lab_filterProof backendProof word_simpProof data_to_word_gcProof.
From Stdlib Require Setoid Lia ZArith FunctionalExtensionality.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapCopyChecked BootstrapInstalledMemory NativeEntryResources PackedWordMemory InstallationDomains SourceMemoryInstallation BootstrapMemory BaselineCertificate.
From InitE.Target Require RegisterNameFacts Configuration.
From Galette.cakeml.semantics.proofs Require semanticsProps.

Module Qds3.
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
Import Qdrm Qdr3 QdrX QdrY Qdrn Qds0 Qdru Qdrw Qdrx Qdrz QdrQ QdrV QdrW Qds1 Qds2.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).


Lemma Ylng p names q en:YlnB p=Some(names,q,en)->p=wordLang.Loop names q en.
Proof. destruct p;try discriminate;intros[= -> -> ->];reflexivity. Qed.
Variable ac:asm.asm_config 64.
Variable cap:N.
Hypothesis ordinary:forall p l s nr ex co br post,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Lemma Ylnh p:forall a s r e c0 b k,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
agrees a s ->checked_path a p r e c0 b k=true ->paid ac 575 p s r e c0 b k.
Proof.
revert p;fix IH 1;intros p fa st r e c0 b k L K S A P;destruct p;try discriminate P.
cbn[checked_path]in P;cbn[supported]in S;apply Bool.andb_true_iff in S as[X Y].
assert(T:valid(wordSem.code st))by(rewrite K;exact rows).
destruct(YlnB p1)as[[[names q]en]|]eqn:V.
- apply Ylng in V;subst p1;cbn[supported]in X.
repeat rewrite Bool.andb_true_iff in P;destruct P as[[[[Z R]H]Q]D];apply N.leb_le in H.
apply seq_paid.
+eapply(rounds_bound ac 575 names q en st r e c0 b(fee 1150 premium p2 r e c0 b k));[exact R|exact H| | |eapply counter_known;eassumption].
*intros x U W;apply ordinary;[lia|congruence|exact X|exact Q].
*intros x z u E W;rewrite(stable _ _ _ _ ltac:(rewrite W;exact T)X E);exact W.
+intros u E;apply ordinary;[pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E));lia| |exact Y|exact D].
rewrite(stable(wordLang.Loop names q en)_ _ _ T X E);exact K.
- apply Bool.andb_true_iff in P as[Q D].
destruct(follow fa p1)as[[[z|]m]|]eqn:F1;try discriminate.
apply seq_paid;[apply ordinary;[exact L|exact K|exact X|exact Q]|].
intros u E;apply(IH p2 m);[pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E));lia|now rewrite(stable _ _ _ _ T X E)|exact Y| |exact D].
exact(proj2(follows _ _ _ _ _ _ _ F1 A E ltac:(discriminate)ltac:(discriminate))).
Qed.
Hypothesis extended:forall p l s nr ex co br post fa,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
(l=36%nat \/l=34%nat) ->agrees fa s ->special(2*N.of_nat l)fa p nr ex co br post=true ->paid ac l p s nr ex co br post.
Lemma Ylni i p s r e:wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
passes i p r e=true ->paid ac(rounds i)p s r e 0 0 0.
Proof.
intros L K S;unfold passes;destruct(i=?156)eqn:B.
- unfold rounds;rewrite B;apply Ylnh;try assumption.
intros j w;unfold read;rewrite lookup_LN;discriminate.
- destruct((i=?157)||(i=?834))%bool eqn:J;rewrite YlnC;[|apply ordinary;assumption].
apply(extended _ _ _ _ _ _ _ _ LN);try assumption.
+unfold rounds;rewrite B,J;destruct(i=?157);auto.
+intros j w;unfold read;rewrite lookup_LN;discriminate.
Qed.
End Credit.
End Qds3.

Module Qds4.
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

Import QdrQ QdrR QdrS QdrT.


Definition probe(j:N):=match List.find(fun e=>fst e=?j)WordPipeline.optimized with
|Some(_,(_,p))=>p|_=>wordLang.Skip end.

Fixpoint loops(p:wordLang.prog 64):list(num_map unit*wordLang.prog 64):=
match p with
|wordLang.Seq b c|wordLang.If _ _ _ b c=>List.app(loops b) (loops c)
|wordLang.Call(Some(_,(_, (q,_))))_ _ _=>loops q
|wordLang.Loop names b _=>[(names,b)]
|_=>[]end.

Definition Yiby id:=match loops(probe id)with
|[(n1,b1);(n2,b2)]=>ready 14 8 17 n1 b1&&ready 14 8 17 n2 b2
|[(n1,b1);(n2,b2);_]=>ready 14 1 8 n1 b1&&ready 14 1 16 n2 b2
|_=>false end.
End Qds4.

Module Qds5.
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
Import Qdrm Qdr3 QdrX QdrY Qdrn Qdro Qds4 QdrT.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma cut_code names s x:wordSem.cut_state names s=Some x ->wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state;destruct(wordSem.cut_env _ _); [|discriminate];intros E;injection E as<-;reflexivity. Qed.
Definition bounded ac l names p en s nr ex co br post credit:Prop:=
forall r u,wordSem.evaluate(wordLang.Loop names p en,s)=(r,u) ->good r ->short r/\
exists d b,track ac(wordLang.Loop names(wticks 2(mark l p))en)s r u d b/\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=credit+wordSem.clock s.
Lemma rounds_bound(step limit:N)ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in
ready 14 step limit names p=true ->fee a premium p nr ex v post v<=v ->
(forall x,wordSem.clock x<=wordSem.clock s ->wordSem.code x=wordSem.code s ->paid ac l p x nr ex v post v) ->
(forall x r u,wordSem.evaluate(p,x)=(r,u) ->wordSem.code x=wordSem.code s ->wordSem.code u=wordSem.code s) ->
counter 14 0 s ->bounded ac l names p en s nr ex co br post(4*(limit+1)+v).
Proof.
intros a v Ready Price Body Stable C.
assert(H:forall n i st,(N.of_nat n+i=limit) ->wordSem.clock st<=wordSem.clock s ->wordSem.code st=wordSem.code s ->
counter 14(step*i)st ->bounded ac l names p en st nr ex co br post(4*(limit+1-i)+v)).
{ induction n as[|n IH];intros i st N L K I z y Run G;rewrite wev_loop in Run.
all:destruct(wordSem.cut_state(names,LN)st)as[x|]eqn:X;[|injection Run as<- _;exfalso;apply(proj1 G);reflexivity];
destruct(wordSem.evaluate(p,x))as[r u]eqn:E;
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as<- _;destruct G;contradiction);
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx;
assert(Kx:wordSem.code x=wordSem.code s)by(rewrite<-K;eapply cut_code;exact X);
destruct(Body x ltac:(lia)Kx _ _ E G1)as[Sh[d[b[T Cost]]]];
pose proof(prefix _ _ _ _ _ _ _ 2%nat T)as A;
change(2*(d+b)+due nr ex v post v r+wordSem.clock u<=fee a premium p nr ex v post v+wordSem.clock x)in Cost;
destruct(counted_iteration 14 step limit names p i st x r u Ready ltac:(lia)I X E(proj1 G1)(proj2 G1))as[(-> &Less&Next)|(-> &Last)];try lia.
all:try solve[
cbn[wordSem.cont_loop]in Run;rewrite bool_decide_eq_true_2 in Run by reflexivity;
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as<- _;exfalso;apply(proj1 G);reflexivity];
injection Run as<- <-;split;[exact Logic.I|];exists(N.of_nat 2+d),b;split;
[eapply Qdro.last;[exact X|exact A|reflexivity|];cbn;auto|
pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in*;lia]].
cbn[wordSem.cont_loop]in Run.
destruct(wordSem.clock u=?0)eqn:Z;[injection Run as<- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
destruct(IH(i+1) (wordSem.dec_clock u)ltac:(lia)ltac:(change(wordSem.clock u-1<=wordSem.clock s);lia)
(Stable _ _ _ E Kx)Next _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat 2+d+e),(b+j);split.
- exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A eq_refl Z U).
- change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;cbn[due]in Cost;lia. }
specialize(H(N.to_nat limit)0 s ltac:(lia) (N.le_refl _)eq_refl). rewrite N.mul_0_r,N.sub_0_r in H;exact(H C).
Qed.
End Credit.
End Qds5.

Module Qds6.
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
Import Qdrm Qdr3 QdrX QdrY Qdrn Qds0 Qdru Qdrw Qdrx Qdrz QdrQ QdrS Qds4 QdrT Qds5.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).



Variable ac:asm.asm_config 64.
Variable cap:N.
Hypothesis ordinary:forall p l s nr ex co br post,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Lemma Ylnj l names p en s nr ex co br post a step limit:
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
(l=36%nat \/l=34%nat) ->agrees a s ->YlnA(2*N.of_nat l)a names p nr ex post step limit=true ->
paid ac l(wordLang.Loop names p en)s nr ex co br post.
Proof.
intros L K S Lev A P. unfold YlnA in P.
repeat rewrite Bool.andb_true_iff in P;destruct P as[[[[Z R]B]H]Q];apply N.leb_le in H,B.
assert(T:valid(wordSem.code s))by(rewrite K;exact rows).
pose proof(rounds_bound step limit ac l names p en s nr ex co br post R H)as Bound.
assert(U:counter 14 0 s)by(eapply counter_known;eassumption).
intros r u E G.
destruct(Bound ltac:(intros x X W;apply ordinary;[lia|congruence|exact S|exact Q])
ltac:(intros x z y F1 W;rewrite(stable _ _ _ _ ltac:(rewrite W;exact T)S F1);exact W)
U r u E G)as[Sh[d[b[Tr Cost]]]].
assert(D:lcount l=2%nat)by(destruct Lev;subst;reflexivity).
split;[exact Sh|];exists d,b;split;[cbn[mark];rewrite D;exact Tr|cbn[fee];lia].
Qed.
Lemma Ylnk a p s u:agrees a s ->wordSem.evaluate(p,s)=(None,u) ->agrees(after a p)u.
Proof.
intros A E;unfold after;destruct(follow a p)as[[[z|]m]|]eqn:H;
try solve[intros j w;unfold read;rewrite lookup_LN;discriminate].
exact(proj2(follows _ _ _ _ _ _ _ H A E ltac:(discriminate)ltac:(discriminate))).
Qed.

Variable l:nat.
Variables nr ex co br post:N.
Lemma Ylnl ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->(match ret with Some(_,(_, (z,_)))=>special(2*N.of_nat l)LN z nr ex co br post&&match h with None=>true|Some(_, (t,_))=>special(2*N.of_nat l)LN t nr ex co br post end|None=>false end)=true ->
YHB ret h r u=Some(q,y) ->supported q=true/\ special(2*N.of_nat l)LN q nr ex co br post=true.
Proof.
destruct dest;[|destruct ret as[[vs[live[ql labels]]]|];discriminate].
destruct ret as[[vs[live[p labels]]]|],h as[[v[handler lab]]|],r as[[| | | | | | |]|];
cbn[YHB supported checked];try solve[intros;discriminate].
all:repeat match goal with|-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u)end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];apply Bool.andb_true_iff in L;injection E as<- _;tauto.
Qed.
End Credit.
End Qds6.

Module Qds7.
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
Import Qdrm Qdr3 QdrX QdrY Qdrn Qds0 Qdru Qdrw Qdrx Qdrz Qds3 QdrQ Qds6.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types(s x u y:wordSem.state 64(N*c)F) (p q:wordLang.prog 64).

Lemma child_credit ret dest args h s p x:
supported(wordLang.Call ret dest args h)=true ->call_child ret dest args h s=Some(p,x) ->
exists idx n,lookup idx(wordSem.code s)=Some(n,p) /\ Some idx=dest.
Proof.
intros Supp C. destruct(YalG _ _ _ _ _ _ _ C)as(_&_&i&n&L).
destruct dest as[d|].
- unfold call_child in C. destruct(wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct(lookup d(wordSem.code s))as[[m q]|]eqn:E; [|discriminate].
destruct(LENGTH _=? m); [|discriminate].
destruct ret as[[vs[live rest]]|];cbn in C.
+destruct(wordSem.cut_envs _ _); [|discriminate]. injection C as<- _. exists d,m;split; [exact E|reflexivity].
+injection C as<- _. exists d,m;split; [exact E|reflexivity].
- destruct ret as[[vs[live[ql labels]]]|];discriminate.
Qed.
Theorem Ylnm ac cap:(forall p l s nr ex co br post,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post) /\ (forall p l s nr ex co br post fa,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
(l=36%nat \/l=34%nat) ->agrees fa s ->special(2*N.of_nat l)fa p nr ex co br post=true ->paid ac l p s nr ex co br post).
Proof.
induction cap as[cap lower]using(well_founded_induction N.lt_wf_0).
assert(Ord:forall p l s nr ex co br post,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post).
{
induction p using wordConvs.prog_nested_ind;intros lev st nr ex co br post Lim Code Supp Loop;
assert(Tab:valid(wordSem.code st))by(rewrite Code;exact rows);
try solve[eapply basic_paid;[reflexivity|exact Supp|exact Code]|discriminate Supp].
- destruct dest as[idx|];[|destruct ret as[[vs[live[ql labels]]]|];discriminate]. apply paid_call;[exact Code|exact Supp| |].
+intros q x r u Call NZ Run Good;destruct(YalG _ _ _ _ _ _ _ Call)as(E&T&_).
destruct(child_credit _ _ _ _ _ _ _ Supp Call)as(i&n&Look&Le).
destruct(Tab _ _ _ Look)as(Q&Price&Q1&Q2&Q3).
injection Le as<-.
eapply Ylnc;[exact Price| | | |exact Run|exact Good];
apply(Ylni ac(wordSem.clock x) (proj1(lower(wordSem.clock x)ltac:(lia))) (proj2(lower(wordSem.clock x)ltac:(lia))));try lia;try assumption;now rewrite E.
+intros b x r u q y Call NZ Run Follow.
destruct(YalG _ _ _ _ _ _ _ Call)as(E&T&i&n&Look).
destruct(continuation lev nr ex co br post _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(YalH _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(proj1(lower(wordSem.clock y)ltac:(lia)));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U(proj1(Tab _ _ _ Look))Run),E.
- cbn[supported checked]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Loop as[X1 X2].
apply seq_paid;[apply IHp1;try assumption;lia|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;try assumption;try lia;now rewrite(stable _ _ _ _ Tab A E).
- cbn[supported checked]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Loop as[X1 X2].
apply if_paid;[apply IHp1|apply IHp2];try assumption;lia.
- cbn[supported]in Supp;pose proof Loop as L;cbn[checked]in L;apply Bool.andb_true_iff in L as[L1 L2];apply N.leb_le in L1;apply loop_paid;[exact L1| |].
+intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(proj1(lower(wordSem.clock(wordSem.dec_clock u))ltac:(unfold wordSem.dec_clock;ws_fields;lia)));[lia| |exact Supp|exact Loop].
change(wordSem.code u=fromAList measured_words);now rewrite(stable _ _ _ _ T Supp E),(cut_code _ _ _ X).
}
split;[exact Ord|].
induction p using wordConvs.prog_nested_ind;intros lev st nr ex co br post fa Lim Code Supp Lev Ag Sp;
assert(Tab:valid(wordSem.code st))by(rewrite Code;exact rows);
cbn[special]in Sp;apply Bool.orb_true_iff in Sp as[Ch|Sp];try solve[apply Ord;assumption|discriminate Sp].
- destruct dest as[idx|];[|destruct ret as[[vs[live[ql labels]]]|];discriminate]. apply paid_call;[exact Code|exact Supp| |].
+intros q x r u Call NZ Run Good;destruct(YalG _ _ _ _ _ _ _ Call)as(E&T&_).
destruct(child_credit _ _ _ _ _ _ _ Supp Call)as(i&n&Look&Le).
destruct(Tab _ _ _ Look)as(Q&Price&Q1&Q2&Q3).
injection Le as<-.
eapply Ylnc;[exact Price| | | |exact Run|exact Good];
apply(Ylni ac(wordSem.clock x) (proj1(lower(wordSem.clock x)ltac:(lia))) (proj2(lower(wordSem.clock x)ltac:(lia))));try lia;try assumption;now rewrite E.
+intros b x r u q y Call NZ Run Follow.
destruct(YalG _ _ _ _ _ _ _ Call)as(E&T&i&n&Look).
destruct(Ylnl lev nr ex co br post _ _ _ _ _ _ _ _ Supp Sp Follow)as[Q Cy].
destruct(YalH _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(proj2(lower(wordSem.clock y)ltac:(lia))_ _ _ _ _ _ _ _ LN);try lia;try assumption;[|intros j w;unfold read;rewrite lookup_LN;discriminate].
now rewrite Ey,(stable _ _ _ _ U(proj1(Tab _ _ _ Look))Run),E.
- cbn[supported]in Supp;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Sp as[X1 X2].
apply seq_paid;[apply(IHp1 _ _ _ _ _ _ _ fa);assumption|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply(IHp2 _ _ _ _ _ _ _(after fa p1));try assumption;try lia.
+now rewrite(stable _ _ _ _ Tab A E).
+eapply Ylnk;eassumption.
- cbn[supported]in Supp;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Sp as[X1 X2].
apply if_paid;[apply(IHp1 _ _ _ _ _ _ _ fa)|apply(IHp2 _ _ _ _ _ _ _ fa)];assumption.
- cbn[supported]in Supp;repeat rewrite Bool.orb_true_iff in Sp;destruct Sp as[[Sp|Sp]|Sp];eapply(Ylnj ac cap Ord);eassumption.
Qed.
Theorem word_credit ac cap:forall p l s nr ex co br post,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->checked(2*N.of_nat l)premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Proof. exact(proj1(Ylnm ac cap)). Qed.
End Credit.
End Qds7.

Module Qds8.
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
Import Qdrm Qdr3 QdrX Qdrn Qds7.
Section Run.
Context {c ffi_t:Type}.
Theorem priced_entry:forall ac start(s:wordSem.state 64(N*c)ffi_t)k res s1(t:stackSem.state 64 c ffi_t)lens,
wordSem.code s=fromAList measured_words ->charge(premium(Some start))0 0<=8192 ->
wordSem.evaluate(wordLang.Call NONE(SOME start) [0]NONE,s) = (res,s1) /\
good res/\ (forall d,state_rel ac k 0 0(shift d s) (set_clock(clock t+d)t)lens 0) ->
exists ck(t1:stackSem.state 64 c ffi_t)res1,
2*ck<=wordSem.clock s+8192/\
evaluate(Call NONE(inl start)NONE,set_clock(clock t+ck)t) = (res1,t1) /\
(n2w 1:word 64) <>n2w 0/\ (n2w 2:word 64) <>n2w 0/\
if ⌜OPTION_MAP compile_result res=res1⌝ then
wordSem.ffi s1=ffi t1/\ wordSem.clock s1=clock t1
else
res1=SOME(Halt(Word(n2w 2))) /\
isPREFIX(io_events(ffi t1)) (io_events(wordSem.ffi s1)) /\
the(wordSem.stack_limit s1+1) (wordSem.stack_max s1) >wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero(Hev&Hres&H).

destruct(word_credit ac(wordSem.clock s) (wordLang.Call None(Some start) [0]None)O s 0 0 0 0 0(N.le_refl _)price eq_refl eq_refl _ _ Hev Hres)as(_&d&b&T&L).
specialize(T 0);rewrite N.add_0_r in T;destruct T as[Run B].
specialize(H d);pose proof H as HS;sr_destr HS.
cbn[fee]in L.
assert(Bound:2*(d+b)<=wordSem.clock s+8192)by lia.
destruct(B k 0 0 res(shift 0 s1) (set_clock(clock t+d)t)Nil(LENGTH(bitmaps t))Nil
(LENGTH(bitmaps t)) (Seq Skip(Call NONE(inl start)NONE))lens)as(ck&t1&res1&bound&Ev&HR).
{ split; [exact Run|]. split; [exact(proj1 Hres)|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn;reflexivity|]. split; [cbn;lia|]. split; [cbn;lia|]. split; [cbn;reflexivity|].
split; [intros z Hz;cbn in Hz;cbv[pred_set.IN pred_set.UNION pred_set.EMPTY]in Hz;tauto|]. cbn[QdrY.mark wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists(d+ck),t1,res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [rewrite N.add_assoc;exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct(decide(OPTION_MAP compile_result res=res1))as[E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by(intros C;exact(C E)).
replace(wordSem.clock s1)with(wordSem.clock(shift 0 s1))by(change(wordSem.clock s1+0=wordSem.clock s1);lia).
destruct res as[[x ys|x y|bn|cn| | |fe|]|];
first[exact HR
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
|exact(state_rel_ffi_clock _ _ _ _ _ _ _ _(proj1 HR))
|destruct HR as(l0&l&HR0&_);exact(state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qds8.

Module Qds9.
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
 
Import QcIE Qdqt Qdqu Qdql Qdqx Qdr1 Qdr3 QdrY QdrZ Qds8.
Lemma Ylnn:YalR QdrZ.raw=true.
Proof. vm_compute;reflexivity. Qed.
Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList measured_words)w in
state_rel.state_rel ac regs 0 0(wordSem.set_code book w)t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,2*fuel<=3*n+8192/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
assert(good:Qdrn.good r)by(split;[exact ok|intros ->;exact answer]).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(Qds8.priced_entry ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens
eq_refl ltac:(vm_compute;discriminate) (conj run(conj good(fun d:N=>comp_semantics.state_rel_with_clock _ _ _ _ _ _(k+d)related))))
as(extra&v&z&cost&exec&nz1&nz2&post).
change(2*extra<=k+8192)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.
End Qds9.

Module QdsA.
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
Import Qdqw QdrP.
Definition finished {a}(r:option(result a)):=r<>Some TimeOut/\r<>Some(Halt(Word(n2w 2))).
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t:state a c ffi_t.
Definition allowance(b:bool)(r:option(result a)):N:=if b&&negb(bad_fun_return r)then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct(_&&_);lia. Qed.
Lemma known_regs(s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N(word_loc a))p:valid sizes s ->find_code d rr(code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(Ylmn sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(Ylmn sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space(t:state a c ffi_t) :set_stack_space(stack_space t)t=t.
Proof. destruct t;reflexivity. Qed.
Lemma related_clock i s t:state_rel i s t ->clock t=clock s.
Proof. intros(cd&_& -> &_);reflexivity. Qed.
Ltac raw_bound:=lia.
Definition raw_post(b:bool) (i:spt N) (r:option(result a)) (s1 t:state a c ffi_t) (q:prog a) :Prop:=
exists ck t1 k1,
ck=0/\ state_rel i s1 t1/\
evaluate(q,set_clock(clock t+ck)t) = (r,set_stack_space k1 t1) /\
(r<>SOME TimeOut/\ r<>SOME(Halt(Word(n2w 2))) ->k1=stack_space t1).

Lemma simple_price b i(p:prog a)s t r s1:
simple p=true ->evaluate(p,s) = (r,s1) ->state_rel i s t ->raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct(state_rel_inv _ _ _ Hr)as(c0& -> &Hr').
destruct(evaluate_simple_set_code p s r s1 c0 Hs He)as[Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r,set_clock_clock,E. f_equal.
- intros _;reflexivity.
Qed.
Lemma same_code_price b i(q:prog a)s s1 c0 r:
state_rel i s(set_code c0 s) ->code s1=code s ->
evaluate(q,set_code c0 s) = (r,set_code c0 s1) ->
raw_post b i r s1(set_code c0 s)q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r,set_clock_clock,E. reflexivity.
- intros _;reflexivity.
Qed.
Theorem raw_simulation:forall(x:prog a*state a c ffi_t)t i r s1,
evaluate x= (r,s1) ->r<>SOME Error ->finished r ->state_rel i(snd x)t ->forall b,valid sizes(snd x) ->legal sizes b(fst x)=true ->
raw_post b i r s1 t(comp_top i(fst x)) /\ raw_post b i r s1 t(comp i(fst x)).
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Clean Hrel b V Legal;cbn[fst snd]in*.
destruct(simple p)eqn:Hs.
{ destruct(simple_comp i p Hs)as[E1 E2];rewrite E1,E2;split;eapply simple_price;eauto. }
destruct p;try discriminate Hs;cbn[legal]in Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct o as[[rh[lr[l1 l2]]]|].
2: {  
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (Call NONE s0 o0))by(split;exact G).
destruct(find_code s0(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' &Oi' &Ef').
destruct(negb(bool_decide(o0=NONE)))eqn:Eh; [injection He as<- <-;congruence|].
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Eh,Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(prog0,dec_clock s) (Call NONE s0 o0,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Clean Hd true V(known_regs s _ _ _ V Ef))as[(ck&t1&k1&Bk1&R&E&K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',Eh,clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate,E,Eb. reflexivity. }
set(h' :=match o0 with None=>None|Some(p2, (k1,k2)) =>Some(comp i p2, (k1,k2))end).
enough(G:raw_post b i r s1(set_code cd s) (Call(Some(comp i rh, (lr, (l1,l2))))s0 h'))
by(assert(Hc:comp i(Call(Some(rh, (lr, (l1,l2))))s0 o0) =
Call(Some(comp i rh, (lr, (l1,l2))))s0 h')
by(subst h';destruct o0 as[[? [? ?]]|];reflexivity);
cbn[comp_top];rewrite Hc;split;exact G).
destruct(find_code s0(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' &Oi' &Ef').
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock(set_var lr(Loc l1 l2)s)))as[res s2]eqn:Ev.
assert(Hres:res<>SOME Error)by(intros ->;injection He as<- <-;congruence).
assert(Hcs:clock(dec_clock(set_var lr(Loc l1 l2)s)) <clock s)
by(unfold dec_clock;rewrite clock_set_clock';change(clock(set_var lr(Loc l1 l2)s))with(clock s);lia).
assert(Hlt:eval_lt(prog0,dec_clock(set_var lr(Loc l1 l2)s)) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))
by(apply eval_lt_clock;exact Hcs).
assert(Hd:state_rel i' (dec_clock(set_var lr(Loc l1 l2)s)) (set_code cd(dec_clock(set_var lr(Loc l1 l2)s))))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s2 Ev Hres ltac:(split;intros ->;injection He as<- <-;destruct Clean;congruence)Hd true V(known_regs s _ _ _ V Ef))as[(ck&t1&k1&Bk1&R&E&K)_].
cbn[fst FST]in E;autorewrite with stkcode in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(O2:state_ok i(code s2))
by(apply(state_ok_mono _(code(dec_clock(set_var lr(Loc l1 l2)s)))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))]).
assert(R' :state_rel i s2 t1)by(apply(state_rel_reindex i'); [exact R|exact O2]).
 
assert(Tcall:forall ck',evaluate(Call(Some(comp i rh, (lr, (l1,l2))))s0 h',
set_clock(clock(set_code cd s) +ck') (set_code cd s)) =
match evaluate(comp_top i' prog0,set_code cd(set_clock(clock(dec_clock(set_var lr(Loc l1 l2)s)) +ck')
(dec_clock(set_var lr(Loc l1 l2)s))))with
| (SOME(Result x),s3) =>
if negb(bool_decide(x=Loc l1 l2))then(SOME Error,s3)else evaluate(comp i rh,s3)
| (SOME(Exception x),s3) =>
match h' with
|NONE=> (SOME(Exception x),s3)
|SOME(h, (l1,l2)) =>if negb(bool_decide(x=Loc l1 l2))then(SOME Error,s3)else evaluate(h,s3)
end
| (NONE,s3) => (SOME Error,s3)
| (SOME(Break _),s3) => (SOME Error,s3)
| (SOME(Continue _),s3) => (SOME Error,s3)
| (res,s3) => (res,s3)
end).
{ intros ck'. rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',clock_set_clock'.
replace(clock s+ck' =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as[[x|x|n|n|w| |f|]|];try(injection He as<- <-;congruence);try congruence.
+  
destruct(bool_decide(x=Loc l1 l2))eqn:Ex;cbn[negb]in He; [|injection He as<- <-;congruence].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2:eval_lt(rh,s2) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr Clean R' b(Ylmm sizes _ _ _ _ Ev V) (proj1(andb_prop _ _ Legal)))as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:SOME(Result x) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3,Ex. exact E2.
+  
subst h'. destruct o0 as[[h[k1' k2']]|];cbn beta iota in He|- *.
*destruct(bool_decide(x=Loc k1' k2'))eqn:Ex;cbn[negb]in He; [|injection He as<- <-;congruence].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2:eval_lt(h,s2) (Call(Some(rh, (lr, (l1,l2))))s0(Some(h, (k1',k2'))),s))
by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr Clean R' b(Ylmm sizes _ _ _ _ Ev V) (proj2(andb_prop _ _ Legal)))as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:SOME(Exception x) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3. cbn beta iota. rewrite Ex. exact E2.
*injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
-  
pose proof(andb_prop _ _(proj2(andb_prop _ _ Legal)))as[LeftP RightP].
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p1,s))as[res s']eqn:Ev.
assert(Hlt1:eval_lt(p1,s) (Seq p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(GA:raw_post b i r s1(set_code cd s) (Seq(comp i p1) (comp i p2))).
{ destruct res as[res0|].
- injection He as<- <-.
destruct(IH _ Hlt1 _ i _ _ Ev Hr Clean Hr' b V LeftP)as[_(ck&t1&k1&Bk1&R&E&K)].
exists ck,t1,k1;split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn[FST fst]in E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E. reflexivity.
- destruct(IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate)ltac:(split;discriminate)Hr' b V LeftP)as[_(ck&t1&k1&Bk1&R&E&K)].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
cbn[FST fst]in E;rewrite with_stack_space in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(Hlt2:eval_lt(p2,s') (Seq p1 p2,s)).
{ destruct(N.eq_dec(clock s') (clock s))as[Ec|Ec];
[right;split; [exact Ec|cbn[psize fst];lia]|left;cbn[snd];lia]. }
destruct(IH _ Hlt2 _ i r s1 He Hr Clean R b(Ylmm sizes _ _ _ _ Ev V)RightP)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[FST fst]in E2.
exists(ck+ck2),t2,k2;split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt: @NONE(result a) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3. exact E2. }
split; [cbn[comp_top];exact GA|].
cbn[comp];unfold comp_seq.
destruct(dest_case p1 p2)as[[k dest]|]eqn:Edc; [|exact GA].
destruct(sptree.lookup dest i)as[l|]eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as[-> ->]. clear GA Hlt1.
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(O _ _ Eli)as[q Eq].
destruct(L _ _ Eq)as(i' &Oi' &Eq'). cbn[comp_top comp]in Eq'.
 
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(use_stack s)eqn:Eus;cbn[negb]in Ev; [|injection Ev as<- <-;injection He as<- <-;congruence].
destruct(LENGTH(stack s) <? stack_space s+k)eqn:Elen;
[injection Ev as<- <-;injection He as<- <-;congruence|].
injection Ev as<- <-. apply N.ltb_ge in Elen.
 
rewrite evaluate_eqn in He;cbn[evaluate_body find_code]in He.
change(code(set_stack_space(stack_space s+k)s))with(code s)in He.
rewrite Eq, (proj2(bool_decide_spec(@NONE(prog a* (N*N)) =NONE))eq_refl)in He. cbn[negb]in He.
change(clock(set_stack_space(stack_space s+k)s))with(clock s)in He.
set(s'' :=set_stack_space(stack_space s+k)s)in He.
assert(Hcd:forall X:state a c ffi_t,code X=cd ->sptree.lookup dest(code X) =SOME(Seq(StackAlloc l) (comp i' q)))
by(intros X ->;exact Eq').
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-;destruct Clean;congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite(evaluate_eqn(Seq(StackAlloc l)q))in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
rewrite(ev_stackalloc l(dec_clock s'')Eus)in He.
replace(stack_space(dec_clock s''))with(stack_space s+k)in He by reflexivity.
destruct(stack_space s+k<? l)eqn:Ea.
{ cbn beta iota in He;cbn[bad_fun_return]in He;injection He as<- <-;destruct Clean;congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set(s3:=set_stack_space(stack_space s+k - l) (dec_clock s''))in He.
destruct(evaluate(q,s3))as[res2 s4]eqn:Eq3.
destruct(bad_fun_return res2)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hc3:clock s3=clock s - 1)by reflexivity.
assert(Hlt3:eval_lt(q,s3) (Seq(StackFree k) (Call NONE(inl dest)NONE),s))
by(apply eval_lt_clock;rewrite Hc3;lia).
assert(Hd3:state_rel i' s3(set_code cd s3))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
pose proof(proj1 V _ _ Eq)as Safe.
unfold Ylml in Safe;cbn[legal]in Safe.
assert(BodyOk:legal sizes(negb(receives dest))q=true).
{ destruct(receives dest);cbn in Safe|-*;repeat rewrite Bool.andb_true_iff in Safe;tauto. }
destruct(IH _ Hlt3 _ i' res2 s4 Eq3 Hr Clean Hd3(negb(receives dest))V BodyOk)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[FST fst]in E2. autorewrite with stkcode in E2.
assert(R2' :state_rel i s4 t2).
{ apply(state_rel_reindex i'); [exact R2|].
apply(state_ok_mono _(code s3)); [exact O|exact(proj2(evaluate_mono _ _ _ _ Eq3))]. }
destruct(l=? k)eqn:E1; [apply N.eqb_eq in E1;subst l|destruct(l<? k)eqn:E2'].
+exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by(apply Hcd;reflexivity).
replace(clock(set_clock(clock(set_code cd s) +ck2) (set_code cd s)) =? 0)with false
by(symmetry;apply N.eqb_neq;stk_fields;lia).
replace(dec_clock(set_clock(clock(set_code cd s) +ck2) (set_code cd s)))
with(set_code cd(set_clock(clock s3+ck2)s3)).
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+apply N.ltb_lt in E2'.
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with|- context[evaluate(Seq(StackFree ?n) ?p2, ?X)] =>
rewrite(ev_seq_none _ p2 X _(ev_stackfree n X Eus
ltac:(unfold set_clock,set_code;cbn[stack_space stack];lia)))end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with|- context[(clock ?X=? 0)] =>
replace(clock X=? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with|- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3+ck2)s3))end.
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+apply N.ltb_ge in E2'. assert(Hlk:k<l)by(apply N.eqb_neq in E1;lia).
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with|- context[evaluate(Seq(StackAlloc ?n)_, ?X)] =>
rewrite(ev_seq_none _ _ _(set_stack_space(stack_space X - n)X))
by(rewrite ev_stackalloc by exact Eus;
replace(stack_space X<? n)with false by(symmetry;apply N.ltb_ge;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[stack_space];lia);
reflexivity)end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with|- context[(clock ?X=? 0)] =>
replace(clock X=? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with|- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3+ck2)s3))end.
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[x|]eqn:Ex; [|injection He as<- <-;congruence].
destruct(get_var_imm r0 s)as[y|]eqn:Ey; [|injection He as<- <-;congruence].
cbn[comp_top comp].
destruct(wordSem.word_cmp c0 x y)as[[|]|]eqn:Ec; [| |injection He as<- <-;congruence];
[assert(Hlt:eval_lt(p1,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)
|assert(Hlt:eval_lt(p2,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)];
(destruct(IH _ Hlt(set_code cd s)i r s1 He Hr Clean Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto))as[_(ck&t1&k1&Bk1&R&E&K)];
enough(G:raw_post b i r s1(set_code cd s) (If c0 n r0(comp i p1) (comp i p2)))by(split;exact G);
exists ck,t1,k1;split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn;cbn[evaluate_body];
rewrite get_var_set_clock,get_var_imm_set_clock,get_var_set_code,get_var_imm_set_code,Ex,Ey,Ec;
exact E).
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (Loop(comp i p)))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p,s))as[res s']eqn:Ev.
assert(Hlt:eval_lt(p,s) (Loop p,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(Hres:res<>SOME Error)by(intros ->;cbn in He;injection He as<- <-;congruence).
destruct(IH _ Hlt _ i res s' Ev Hres ltac:(split;intros ->;injection He as<- <-;destruct Clean;congruence)Hr' b V Legal)as[_(ck&t1&k1&Bk1&R&E&K)].
cbn[fst FST]in E.
assert(Ax:allowance b(exit_loop res)=allowance b res).
{ destruct res as[[| |n| | | | |]|];try reflexivity;cbn[exit_loop];destruct(n=?0);reflexivity. }
destruct(cont_loop res)eqn:Ecl.
2: { injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl;reflexivity.
- intros[H1 H2];apply K;split;intros ->; [apply H1|apply H2];reflexivity. }
assert(NoPay:allowance b res=0)by(destruct(cont_loop_IMP res Ecl)as[->| ->];destruct b;reflexivity).
assert(Hk:k1=stack_space t1)
by(apply K;destruct(cont_loop_IMP res Ecl)as[->| ->];split;discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as(cd1&D1&Et1&O1&L1).
destruct(clock s' =? 0)eqn:Ez.
{ injection He as<- <-. exists ck, (empty_env t1), (stack_space(empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1;rewrite empty_env_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl.
replace(clock t1)with(clock s')by(subst t1;reflexivity). rewrite Ez,with_stack_space;reflexivity.
- intros[H _];congruence. }
apply N.eqb_neq in Ez.
assert(Hcl:clock s' <=clock s)by exact(evaluate_clock _ _ _ _ Ev).
assert(Hlt2:eval_lt(STOP(Loop p),dec_clock s') (Loop p,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i(dec_clock s') (dec_clock t1))
by(subst t1;rewrite dec_clock_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity).
destruct(IH _ Hlt2 _ i r s1 He Hr Clean Hd b(Ylmm sizes _ _ _ _ Ev V)Legal)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2;unfold STOP in E2;cbn[comp]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:res<>SOME TimeOut)by(destruct(cont_loop_IMP res Ecl)as[->| ->];discriminate).
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3,Ecl,clock_set_clock'.
assert(Hc1:clock t1=clock s')by(subst t1;reflexivity).
replace(clock t1+ck2=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by lia. unfold STOP;exact E2.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (JumpLower n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[[x|]|]eqn:Ex;try(injection He as<- <-;congruence).
destruct(get_var n0 s)as[[y|]|]eqn:Ey;try(injection He as<- <-;congruence).
destruct(word_cmp Lower x y)eqn:Ec.
2: { injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;
rewrite Ex,Ey,Ec;reflexivity. }
cbn[find_code]in He.
destruct(sptree.lookup n1(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' &Oi' &El').
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite Ex,Ey,Ec.
cbn[find_code];rewrite El',Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(prog0,dec_clock s) (JumpLower n n0 n1,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Clean Hd true V(Ylmn sizes s _ _ V El))as[(ck&t1&k1&Bk1&R&E&K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite ?get_var_set_clock,Ex,Ey,Ec.
cbn[find_code];rewrite El',clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (StoreConsts n n0 o))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(negb(use_store s))eqn:E1; [injection He as<- <-;congruence|].
destruct(negb(use_alloc s) &&IS_SOME o)%bool eqn:E2; [injection He as<- <-;congruence|].
destruct(check_store_consts_opt n n0 o(code s))eqn:E3;cbn[negb]in He; [|injection He as<- <-;congruence].
destruct(store_const_sem n n0 s)as[r' s']eqn:E4;injection He as -> ->.
apply same_code_price; [exact Hr'|apply(store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite E1,E2.
replace(check_store_consts_opt n n0 o cd)with true.
+cbn[negb];rewrite E4;reflexivity.
+symmetry;destruct o as[m|]; [|reflexivity]. cbn[check_store_consts_opt]in E3|- *.
apply bool_decide_spec in E3;apply bool_decide_spec.
destruct Hr' as(c1&_&Ec1&_&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ E3)as(i' &_& ->). reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (LocValue n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(classical_dec(loc_check(code s) (n0,n1)))as[Hl|]; [|injection He as<- <-;congruence].
injection He as<- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
destruct(classical_dec(loc_check cd(n0,n1)))as[_|Hn]; [reflexivity|exfalso;apply Hn].
destruct Hr' as(c1&D&Ec1&_&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct Hl as[[->Hd]|(m&e&Hm&Hin)]; [left;split; [reflexivity|rewrite D;exact Hd]|].
right. destruct(L _ _ Hm)as(i' &_&Hm'). exists m, (comp_top i' e);split; [exact Hm'|].
rewrite(proj2(get_labels_comp i' e));exact Hin.
-   discriminate Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (RawCall n))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(sptree.lookup n(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
destruct(dest_Seq prog0)as[[x body]|]eqn:Eds; [|injection He as<- <-;congruence].
assert(prog0=Seq x body)as ->by(destruct prog0;cbn in Eds;congruence).
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' &Oi' &El'). cbn[comp_top]in El'.
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(body,dec_clock s) (RawCall n,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Clean Hd true V(proj2(andb_prop _ _(proj2(andb_prop _ _(Ylmn sizes s _ _ V El))))))as[_(ck&t1&k1&Bk1&R&E&K)].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds(s:state a c F)start k r u:
ALL_DISTINCT(MAP FST ds) ->code s=fromAList ds ->
valid(collect_info ds LN)s ->
evaluate(Call None(inl start)None,set_clock k s)=(r,u) ->r<>Some Error ->finished r ->
exists fuel v,fuel<=k/\
evaluate(Call None(inl start)None,set_clock fuel(set_code(fromAList(compile ds))s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc V E Hr Good.
set(i:=collect_info ds LN).
assert(Hrel:state_rel i(set_clock k s) (set_clock k(set_code(fromAList(compile ds))s))).
{ exists(fromAList(compile ds)). split; [|split; [reflexivity|split]].
- change(code(set_clock k s))with(code s);rewrite Hc;apply domain_fromAList_compile.
- change(code(set_clock k s))with(code s);rewrite Hc;apply state_ok_collect_info;exact HD.
- change(code(set_clock k s))with(code s);rewrite Hc. intros n b Hn.
exists i;split; [apply state_ok_collect_info;exact HD|].
rewrite sptree.lookup_fromAList in Hn|- *. unfold compile;fold i.
rewrite ALOOKUP_MAP;cbv beta;rewrite Hn;reflexivity. }
destruct(raw_simulation i(Call NONE(inl start)NONE,set_clock k s)_ i r u E Hr Good Hrel false V eq_refl)
as[(ck&t1&k1&B&R&run&_)_].
exists(k+ck),(set_stack_space k1 t1). split; [lia|].
split; [exact run|]. destruct R as(cd&_& -> &_);reflexivity.
Qed.
End QdsA.

Module QdsB.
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
 
Import QcIE Qdqt Qdqu Qdql Qdqx Qdr1 Qdr3 QdrY Qds9 Qdrh QdrZ.


Definition Ylno {c F} co(s:stackSem.state 64 c F) :=
stack_allocProof.make_init YS5(fromAList ds)co s.
Definition approved:=List.forallb(fun t=>Qdqw.Ylml(stack_rawcall.collect_info ds LN) (fst t) (snd t))ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f))QdrZ.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s:stackSem.state 64 c F) :
stackSem.code s=fromAList QdrZ.raw ->
(forall i,fst(snd(stackSem.compile_oracle s i))=[]) ->YalM s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with(x:=(idx,p))in approved; [exact approved|exact L].
- intros i k p H;rewrite oracle in H;discriminate.
Qed.

Theorem guest_half_entry {c} (t:stackSem.state 64 c HostMemory)k r u:
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->QdsA.finished r ->
exists fuel v,fuel<=k/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,
stackSem.set_clock fuel(stackSem.set_code(fromAList QdrZ.raw)t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok good. rewrite<- QdrZ.raw_eq.
eapply QdsA.raw_entry; [|exact code| |exact E|exact ok|exact good].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof approved_ok as G.
unfold approved in G;rewrite List.forallb_forall in G.
exact(G(d,p)H).
Qed.
Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList measured_words)w in
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0(wordSem.set_code book w)t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=(3*n+8192)/2/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList QdrZ.raw)t))=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)
as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
assert(good:QdsA.finished(OPTION_MAP gc.compile_result wr)).
{ clear -answer. destruct wr as[[| | | | | | |]|];try(split;discriminate);exact(False_rect _ answer). }
destruct(guest_half_entry t k _ u codeT Empty run ok good)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList measured_words)w in
stackSem.code t=fromAList ds ->
let raw:=stackSem.set_code(fromAList QdrZ.raw)t in
stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0(wordSem.set_code book w)t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=(3*n+8192)/2/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)
as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalQ rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList measured_words)w in
let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed:=stack_namesProof.make_init YOm(fromAList measured_removed)rename_oracle s in
let before:=stack_removeProof.make_init_any YHc YCy bm space oracle false(asm.addr_offset ac)YyH(fromAList QdrZ.allocated)removed in
let t:=Ylno co before in
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location oracle QdrZ.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList metered ->compile_oracle s=(I ## (stack_names.compile YOm ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0(wordSem.set_code book w)t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=(3*n+8192)/2+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YS5(fromAList QdrZ.raw)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YS5 raw).
{ apply YalU;[apply YalS,Ylnn|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply YalV;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YS5(regs raw)raw=before).
{ apply YalT; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold YS5;rewrite QdrZ.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList QdrZ.raw)t=raw).
{ unfold t,raw,Ylno,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YS5(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)
as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QdsB.

Module QdsC.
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



Import Qdql Qdr3 Qdqx QdrY QdrZ.
Definition stack_result:= (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false stamped=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions:EVERY(fun '(n,(m,prg)) =>wordConvs.flat_exp_conventions prg&&
wordConvs.post_alloc_conventions(reg_count ac-(5+LENGTH(avoid_regs ac)))prg)stamped.
Proof. vm_compute;reflexivity. Qed.
End QdsC.

Module QdsD.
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


Import Qdqx Qdr3 QdrC QdrN QdrF QdrG QdrY QdrZ QdsC.
Definition startup input ms:=stackSem.set_code(fromAList ds) (compiled_stack_start input ms).
Definition sizes(code:num_map(N*wordLang.prog 64)):=mapi
(fun(_:N) '(arg_count,prog0)=>FST(SND(word_to_stack.compile_prog ac false prog0 arg_count CompilerConfig.regs(Nil,0))))code.
Lemma Ylnp:sizes(fromAList measured_words)=sizes book.
Proof. vm_cast_no_check(eq_refl(sizes book)). Qed.
Local Opaque ds measured_words stamped compiled_stack_start.
Lemma restamp(t:stackSem.state 64 _ HostMemory) :
wordSem.set_code book(comp_semantics.make_init ac CompilerConfig.regs t(fromAList measured_words)word_oracle)=
comp_semantics.make_init ac CompilerConfig.regs(stackSem.set_code(fromAList ds)t) (fromAList stamped)word_oracle.
Proof.
unfold comp_semantics.make_init,wordSem.set_code.
pose proof Ylnp as E;unfold sizes in E;rewrite E;reflexivity.
Qed.
Lemma Ylnq(t:stackSem.state 64 _ HostMemory) (m:num_map(stackLang.prog 64)):
comp_semantics.init_state_ok ac CompilerConfig.regs t word_oracle ->
comp_semantics.init_state_ok ac CompilerConfig.regs(stackSem.set_code m t)word_oracle.
Proof. exact(fun h=>h). Qed.
Lemma Ylnr {c F} (t:stackSem.state 64 c F)m:
stackSem.bitmaps(stackSem.set_code m t)=stackSem.bitmaps t.
Proof. reflexivity. Qed.
Lemma relation input ms(R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0(wordSem.set_code book(compiled_word_start input ms)) (startup input ms) []0.
Proof.
unfold compiled_word_start;rewrite restamp.
unfold startup. apply YalW.
rewrite stack_result_eq. split;[reflexivity|]. split;[reflexivity|].
split;[apply Ylnq;exact(initial_word_invariant input ms R)|].
Local Transparent stamped measured_words.
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[|exact optimized_conventions].
rewrite Ylnr.
change(isPREFIX(fst Stack.stackResult) (stackSem.bitmaps(compiled_stack_start input ms))).
rewrite(installed_stack_bitmaps input ms R).
assert(E:fst Stack.stackResult=Artifacts.bitmaps)by(vm_compute;reflexivity).
rewrite E;apply isPREFIX_REFL.
Qed.
End QdsD.

Module QdsE.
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
Import QcIE.

Import QcIF QcIU QcIb QcIc QcIV.


 
Import Qdrc Qdrd Qdrg Qdrk QdrG QdrO Qdr3 QdrY QdrZ QdsB QdsD.
Local Transparent stack_allocProof.make_init.
Lemma Ylns {c F} co(s:stackSem.state 64 c F):
Ylno co s=stackSem.set_code(fromAList QdrZ.ds) (Qdr2.guest_raw_input co s).
Proof. reflexivity. Qed.
Local Opaque stack_allocProof.make_init.
Definition word_inputs n:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall ms,target_state_rel riscvTarget bootstrapEndpoint ms ->
Yhtg(compiled_word_start input ms)out events n.
Theorem word_renamed_runs:forall n,word_inputs n ->renamed_run_budget((3*n+8192)/2+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=compiled_word_start input ms).
assert(restored:wordSem.set_code(fromAList measured_words)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k&r&u&bound&E&outcome&trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=(3*n+8192)/2+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v)).
2:{ destruct goal as(fuel&wr&v&B&E1&O&_);exists fuel;split;[exact B|exists wr,v;exact(conj E1 O)]. }
apply(renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs[]w
(named_start input ms)out events n).
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- rewrite Ylns. change(state_rel.state_rel ac CompilerConfig.regs 0 0(wordSem.set_code book w)
(stackSem.set_code(fromAList QdrZ.ds) (compiled_stack_start input ms)) []0).
rewrite(YlnM input ms R). exact(QdsD.relation input ms R).
- exact(eq_ind_r(fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location)safe restored).
- rewrite restored. exact cost.
Qed.

Definition Ylnt n:=23077+(13*((3*n+8192)/2+1)+2875).
Theorem Ylnu n:word_inputs n ->
Certificate(YVt baselineSubmission(Ylnt n))(finite(Ylnt n)).
Proof. intro H;exact(weighted_run_certificate _(word_renamed_runs _ H)). Qed.
End QdsE.

Module QdsF.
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

Import Qa4o Qdr4 Qdr0 Qdr3 Qdr9 QdrC QdrD QdrG QdrH QcIf QcJ2 QcJ3 QcIY QdrI Qdr5 QdrM QdrO QdsE.
Import crep_to_loopProof.
Import Qa4O Qa4p Qa1v Q09.
Import Challenge NatE.
Import BaselineCertificate.
Import crep_to_loop.
Import Qa4P.
Import SourceDeclarations Observations SubmissionModel.
Import pan_to_wordProof.
Definition metered_initial input mem k target_mem:=
let s:=Yakr input mem k target_mem in
@loopSem.mk_state 64 HostMemory(loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s)k(fromAList Ylmv)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList Ylmv)(fromAList Ylms).
Proof.
intros i args p L;split.
- rewrite<-Ylmw;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY(fun f=>ALL_DISTINCT(fst(snd f)))Ylmv)by(vm_compute;reflexivity).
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
Import GasLimit.
Import Submission.
Import Qnh.
Definition Ylnv input mem target_mem out events cap:Prop:=forall start_clock:N,
exists fuel r u,fuel<=cap/\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,loopSem.set_clock fuel(metered_initial input mem start_clock target_mem))=(r,u) /\
Yaks r out/\ events=io_events(loopSem.ffi u).
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDC input mem)) ->
loop_to_wordProof.state_rel(metered_initial input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
Ylnv input mem(wordSem.memory w)out events cap ->
exists k r u,k<=cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\
YT1 r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price.
destruct(price(wordSem.clock w))as(k&r&u&B&E&O&obs).
set(s:=metered_initial input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)
r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split. { exact E. } split. { exact ok. } split. { apply loop_to_wordProof.state_rel_with_clock,R. }
split. { exact locals_ok. } split. { exact ret. } split. { vm_compute;intuition congruence. }
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Yaks]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDC input mem)) ->
loop_to_wordProof.state_rel(metered_initial input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
wordSem.code w=fromAList Ylms ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->
Ylnv input mem(wordSem.memory w)out events cap ->
exists k r u,k<=cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,
wordSem.set_clock k(wordSem.set_code(fromAList measured_words)w))=(r,u) /\
YT1 r out/\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced)
as(k&r&u&budget&run&answer&events_ok).
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(QdrM.optimized_word_run _ _ _ _ w first_name k r u WordPipeline.word_pipeline_eq(proj1 Yln7) (proj2 Yln7)code stack gc run ok)
as(v&compiled&clk&trace&depth).
exists k,r,v;split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.

Definition Ylnw cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->forall target_mem,
mem_rel Y21 target_mem(crepSem.memaddrs(YDC input Y21)) ->
Ylnv input Y21 target_mem out events cap.
Theorem clock_word_inputs C:Ylnw C ->word_inputs C.
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YS5));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList measured_words)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y21 w out events C YalZ
(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc(cost _(installed_memory_relation input ms R))).
Qed.
End QdsF.

Module QdsG.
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
Import Qdqk.
Lemma expression_clock_witness {a F} ps price(s:crepSem.state a F)t ctxt l ck st:
YakB ps=Some price ->rels s t ctxt l ->
evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->
crepSem.clock s=clock st ->ck=price.
Proof. exact(Qa47.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a:N} {F:Type}.

Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n:
simulation_within c1 s m ->
(forall u,crepSem.evaluate(c1,s)=(None,u) ->simulation_within c2 u(n u)) ->
simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H.
rewrite crepSem.fcl_evaluate in H.
destruct(crepSem.evaluate(c1,s))as[r1 st]eqn:E1.
assert(ok:r1<>Some crepSem.Error)by(intros ->;injection H as<- _;exact(Hne eq_refl)).
destruct(first r1 st t ctxt l E1 ok Hr)as(ck1&t1&B1&T1&R1&R2&R3&R4&P1).
destruct r1 as[r|].
- injection H as<- <-. exists ck1,t1;split; [exact B1|]. split.
+cbn[compile];rewrite ev_Seq,T1. destruct r;reflexivity.
+repeat(split; [assumption|]);exact P1.
- cbn[nc_res nc_post]in T1,P1.
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))
as(ck2&t2&B2&T2&S1&S2&S3&S4&P2).
exists(ck1+ck2),t2;split; [lia|]. split.
+assert(ok1: (None:option(result a))<>Some TimeOut)by discriminate.
pose proof(evaluate_add_clock_eq _ _ _ _ ck2(conj T1 ok1))as T.
rewrite set_clock_set_clock in T;cbn[clock set_clock]in T;rewrite<-N.add_assoc in T.
cbn[compile];rewrite ev_Seq,T;exact T2.
+repeat(split; [assumption|]);exact P2.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
 
Definition Ylnx(s:crepSem.state a F)e(x y:crepLang.prog a) (yes no:N):=
match crepSem.eval s e with
|Some(panSem.Word w)=>let t:=negb(bool_decide(w=n2w 0))in
comparison_cost e+(if t then yes else no)+
match crepSem.evaluate((if t then x else y),s)with(None,_)=>1|_=>0 end
|_=>0 end.
Theorem branch_simulation(s:crepSem.state a F)e c1 c2 m n:
simulation_within c1 s m ->simulation_within c2 s n ->
simulation_within(crepLang.If e c1 c2)s(Ylnx s e c1 c2 m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold Ylnx.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
set(c:=if negb(bool_decide(w=n2w 0))then c1 else c2)in H|-*. rewrite H.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l np le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose:simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')
as(ck2&t1&B&T&Q1&Q2&Q3&Q4&P).
assert(Hbr:forall k,evaluate(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),
set_clock(clock t+ (ck1+k))t) =
let '(r,s0) :=cut_res l(evaluate(compile ctxt l c,set_clock(clock st+k)st'))
in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros k. assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_nested_app _ _ _ _(ev_add1 _ _ _ _ _ E Hnt k)). cbn[nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _(Word w))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn;cbn[evaluate_body].
cbn[set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct(decide(tmp=tmp))as[_|]; [|congruence]. cbv beta iota zeta.
cbn[word_cmp]. unfold c. destruct(negb _);reflexivity. }
destruct res as[r|].
- exists(ck1+ck2),t1. split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T.
destruct r;reflexivity.
+repeat(split; [assumption|]). exact P.
- cbn[nc_res nc_post]in T,P.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T Hnt 1)as T1.
exists(ck1+ (ck2+1)),
(dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1+1)t1))).
split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with false
by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. apply ev_Skip.
+split.
{ destruct Q1 as(A1&A2&A3&A4&A5&A6&A7). unfold state_rel. loop_cbn.
repeat split;try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem declaration_simulation(s:crepSem.state a F)v e prog b:
(forall w,crepSem.eval s e=Some w ->
let u:=crepSem.set_locals(crepSem.locals s|+ (v,w))s in simulation_within prog u(b u)) ->
simulation_within(crepLang.Dec v e prog)s(YakR s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold YakR.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as<- _;congruence].
set(sv:=crepSem.set_locals(crepSem.locals s|+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as<- <-.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l p le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1:=set_var tmp(wlab_wloc value)st).
assert(Hvt:vmax ctxt<tmp)by lia.
assert(Hr1:rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)
as(ck2&t1&bound&T&Q1&Q2&Q3&Q4&P).
exists(ck1+ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].

assert(Hpost: (r0=NONE \/ (exists n,r0=SOME(crepSem.Break n)) \/
(exists n,r0=SOME(crepSem.Continue n))) ->
locals_rel ctxt l(crepSem.res_var(crepSem.locals st0)
(v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' :locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0&Hn0&Hn0d&_).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t:n0<>tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog)
(set_clock(clock st1+ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res];
[left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
split.
{ cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn[dec_ctxt vmax];pose proof(proj1(proj2 R5)_ _ Hn0);lia].
intros v' m Hf. cbn[dec_ctxt vars]in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct(decide(v=v'))as[->|Hne'].
- injection Hf as<-. exact Hn0t.
- intros Heq. apply Hne'. rewrite<- Heq in Hf.
exact(proj1 R5 v v' n0 n0(conj Hn0(conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in*. rewrite domain_insert.
right;exact Hn0d. }
destruct r0 as[[]|];cbn[nc_post];try exact Logic.I.
- congruence.
- apply Hpost;right;left;eexists;reflexivity.
- apply Hpost;right;right;eexists;reflexivity.
- apply Hpost;left;reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a:N} {F:Type}.
Variable e:crepLang.exp a.
Variable c:crepLang.prog a.
Variables budget body:crepSem.state a F ->N.
Theorem while_step s limit:
(forall w,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->
simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) ->
(crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=limit) ->
(forall w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->
crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body(crepSem.dec_clock s)+YHT r(budget st)<=limit/\
((r=None \/r=Some(crepSem.Continue 0)) ->simulation_within(crepLang.While e c)st(budget st))) ->
simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price YaE8.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
assert(Hk:crepSem.clock s=clock t)by apply(rels_clock _ _ _ _ Hr).
assert(Hsub:domain l SUBSET domain(locals t))by apply Hr.
destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(negb(bool_decide(w=n2w 0)))eqn:Ew.
- destruct(crepSem.clock s=? 0)eqn:Ec.
+  
injection H as<- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+  
apply N.eqb_neq in Ec.
set(u:=dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru:rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' :crepSem.eval(crepSem.dec_clock s)e=SOME(panSem.Word w))
by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt+1)l np le tmp nl
(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne:r<>SOME crepSem.Error)
by(intros ->;cbn in H;injection H as<- _;congruence).
assert(nw:w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(YaE8 _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')
as(ck2&t2&B2&T&Q1&Q2&Q3&Q4&P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop:forall K,evaluate(Loop l(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,set_clock(clock t+ (ck1+K))t) =
match(let '(r,s0) :=cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),
set_clock(clock st' +K)st'))in
match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end)with
| (NONE,s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Continue 0),s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Break 0),s) =>cut_res l(NONE,s)
| (res,s) => (exit_loop res,s)
end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite<- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt:forall r',q=SOME r' ->r' <>TimeOut ->
forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2+j))st') =
(q,set_clock(clock t2+j)t2))
by(intros r' ->Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | |k|k|vs|eid|f]|];subst q.
*congruence.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct k as[|k].
-- injection H as<- <-.
exists(ck1+ (ck2+1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne
(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-  
injection H as<- <-.
set(u:=set_locals(inter(locals t)l)t).
assert(Hru:rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt+1)l np le tmp nl
(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' :=set_var tmp(Word w)st).
assert(Hl2:locals_rel ctxt l(crepSem.locals s) (locals st'))
by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
assert(wz:w=n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
pose proof Ee as zero_guard;rewrite wz in zero_guard;pose proof(exit_price ltac:(congruence))as exit_bound.
exists(ck1+2), (set_locals(inter(locals st')l)st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace(clock t+ (ck1+2))with(clock t+ ((ck1+1) +1))by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change(set_locals(inter(locals t)l)t)with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn[cut_res IS_SOME]. cbv beta iota.
change(set_clock(clock st+1) (set_var tmp(Word w)st))with(set_clock(clock st' +1)st').
apply cut_exit. apply Hl2. }
split; [unfold st';srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut;exact Hl2.
Qed.
Hypothesis priced_body:forall s,simulation_within c s(body s).
Hypothesis exit_price:forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->
comparison_cost e+2<=budget s.
Hypothesis YaE8:forall s w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->
crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body(crepSem.dec_clock s) +YHT r(budget st) <=budget s.
End WhilePrice.
End QdsG.

Module QdsH.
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

Import Qa48 Qa49.
Local Open Scope fmap_scope.
Import Qa4E Qdqk.
Section Calls.
Context {a:N} {F:Type}.
Definition priced_execution p(s:crepSem.state a F)budget:=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->
exists ck q u,ck<=budget/\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\
state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
q=nc_res res/\ nc_post ctxt l res s1 u.
Lemma execution_price p s b:priced_execution p s b<->simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q&u&B&E&S&M&G&C& -> &P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u&B&E&S&M&G&C&P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:
evaluate(compile ctx live p,set_clock n t)=(q,u) ->
evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s:crepSem.state a F)caltyp fname argexps callee handler:
(forall p st,call_entry s fname argexps p st ->simulation_within p st callee) ->
(forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) ->call_entry s fname argexps p st ->
crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->
simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->
simulation_within(crepLang.Call caltyp fname argexps)s
(comparisons argexps+ (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) +callee+YAB caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea;
[|injection H as<- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))
as[[prog0 newlocals]|]eqn:Elc; [|injection H as<- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns=? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as<- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE=>false|SOME(rts,_) =>negb(ALL_DISTINCT rts)end)
eqn:Ert; [injection H as<- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1&R2&R3&R4&R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc&len&Hf&Hlen&_).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt+1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)
as(ck1&st2&Eargs&Hgv&S1&S2&S3&S4&S5&Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee:ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta:YakM(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite<-(N.add_0_r(comparisons argexps));apply YakN; [apply YakL;eapply YakF; [apply Forall_forall;intros;apply YakG|exact C]|apply YakP]. }
pose proof(YakI _ _ delta _ _ _ E).
assert(same:clock t=clock st2)by(rewrite<- (rels_clock _ _ _ _ Hr0);apply S1).
cbn[clock set_clock]in*;lia. }
assert(Hdest:find_lab ctxt fname=loc)by(unfold find_lab;rewrite Hf;reflexivity).
rewrite Hdest.
set(lns:=GENLIST I len)in*.
set(nargs:=gen_temps tmp(LENGTH les))in*.
set(env:=fromAList(ZIP(lns,MAP wlab_wloc args))).
set(nctxt:=ctxt_fc(target ctxt) (funcs ctxt)ns lns).
set(body:=ocompile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert(Hlns:LENGTH lns=len)by(unfold lns;apply LENGTH_GENLIST_c).
assert(Hcode2:lookup loc(code st2) =SOME(lns,body)).
{ destruct(proj2 S4 fname ns _ Ebill)as(loc' &len' &Hf' &Hlen' &Hlook').
rewrite Hf in Hf'. injection Hf' as<- <-. exact Hlook'. }
assert(Hfind:forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =
SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' :forall k,get_vars nargs(set_clock k st2) =SOME(MAP wlab_wloc args))
by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk:crepSem.clock s=clock st2)by apply S1.
assert(Hsub:domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq:forall extra rt1 rt2,
evaluate(nested_seq(p++MAP2 Assign nargs les++ [Call rt1(SOME loc)nargs rt2]),
set_clock(clock t+ (ck1+extra))t) =
let '(r,s0) :=evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2+extra)st2)in
match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd:forall rts,ALL_DISTINCT rts=true ->
ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt+1)) =true)
by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s=? 0)eqn:Eck.
{  
injection H as<- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YAB];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YAB];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>
destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb:=sb0)in*end.
set(tb:=set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb:rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl:ALL_DISTINCT lns=true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_&_&Hm). exact Hm. }
assert(Hm:MAP(crepSem.eval s)argexps=MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' :FLOOKUP(funcs ctxt)fname=SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1:LENGTH ns=LENGTH lns)by lia.
assert(HL2:LENGTH args=LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc
(conj Edn(conj Hdl(conj HL1(conj HL2
(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))
as(C1&C2&C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne:rb<>SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as<- _. congruence. }
assert(entered:call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)
Eb Hrbne Hrb)as(raw&q&t1&B2&T0&Q1&Q2&Q3&Q4&Eq&P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),
set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq:forall j,q<>NONE -> (forall n,q<>SOME(Break n)) ->
(forall n,q<>SOME(Continue n)) ->q<>SOME TimeOut ->
evaluate(body,set_clock(clock st2 - 1+ (ck2+j)) (set_locals env st2)) =
(q,set_clock(clock t1+j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0:q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->
evaluate(body,set_clock(clock st2 - 1+ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | |k|k|retvs|eid|f]|];cbv beta iota in H;subst q.
- congruence.
-  
injection H as<- <-. exists(ck1+ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
- cbn in H. injection H as<- _. congruence.
-  
destruct caltyp as[[rts hdl]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs=? LENGTH rts)eqn:Elr;cbn[negb]in H;
[|injection H as<- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers;
[|injection H as<- _;congruence].
injection H as<- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)
as(nl' &Enl&Lnl&Hdom&Hdist).
assert(Hrv:rt_vars(vars ctxt)rts(vmax ctxt+1) =nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)
ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X:=set_vars nl' (MAP wlab_wloc retvs)
(set_locals(inter(locals st2)l) (set_clock(clock t1+1)t1))).
assert(HX:domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in*. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1+ (ck2+1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2+1)_ env body _ _(Hgv' _) (Hfind _)
ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true
by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with false
by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
*split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite<- Elr. reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
destruct caltyp as[[rts[[eid' ph]|]]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en:=vmax ctxt+1).
set(cpe:=compile ctxt l ph).
set(L2:=inter(locals st2)l).
assert(Hlook:forall k,lookup en(locals(set_var en(Word eid)
(set_locals L2(set_clock k t1)))) =SOME(Word eid)).
{ intros k. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide(en=en)); [reflexivity|congruence]. }
destruct(bool_decide(eid=eid'))eqn:Eeq.
*apply bool_decide_spec in Eeq. subst eid'.
set(sh:=crepSem.set_locals(crepSem.locals s)stb).
set(th:=set_var en(Word eid) (set_locals L2 t1)).
assert(Hrh:rels sh th ctxt l).
{ split; [unfold th,sh;pose proof Q1 as Q1';srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut;exact S5|unfold en;lia]. }
assert(Hlth:crepSem.eval_lt(ph,sh) (crepLang.Call(SOME(rts,SOME(eid,ph)))fname argexps,s)).
{ pose proof(crepSem.evaluate_clock _ _ _ _ Eb)as Hcb.
unfold crepSem.eval_lt. cbn[fst snd]. left. unfold sh,sb in*.
cbn[crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock]in*. lia. }
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)
as(ck3&q3&t3&B3&T3&W1&W2&W3&W4&Eq3&P3).
assert(Hev:forall E3,evaluate(Seq Tick cpe,
set_var en(Word eid) (set_locals L2(set_clock(clock t1+ (1+ck3+E3))t1))) =
evaluate(cpe,set_clock(clock th+ (ck3+E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with|- context[(?x=? 0)] =>
replace(x=? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with|- evaluate(?p, ?x) =evaluate(?p, ?y) =>
replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1+ (ck2+ (1+ck3+0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+0))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. replace(ck3+0)with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++repeat(split; [assumption|]). exact P3.
-- assert(Hres:res=NONE)by(destruct res as[[]|];cbn in Eq3;congruence).
subst res. cbn[nc_post]in P3.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T3 Hnt 2)as T3'.
set(Y:=set_locals(inter(locals t3)l)t3).
exists(ck1+ (ck2+ (1+ck3+2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3:domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3+2)t3)with(set_clock(clock(set_clock(clock t3+1)t3) +1)
(set_clock(clock t3+1)t3))
by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3+1)t3))l) (set_clock(clock t3+1)t3))
with(set_clock(clock Y+1)Y)
by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in*. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
*injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
-- cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var(vmax ctxt+1) (Word eid)
(set_locals(inter(locals st2)l) (set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
*split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
injection H as<- <-. exists(ck1+ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
Qed.
End Calls.
End QdsH.

Module QdsI.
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
Import Qdqk QdsG QdsH.
Section ExecutionGrade.
Context {a:N} {F:Type}.
Definition grader:=crepLang.prog a ->crepSem.state a F ->N.
Definition call_parts(child:grader) (s:crepSem.state a F) (kind:option(list N*option(word a*crepLang.prog a)))name es:=
match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with
|Some args,Some(ns,p) =>
if crepSem.clock s=? 0 then(0,0)else
let st:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s)in
(child p st,match kind with
|Some(_,Some(eid,h)) =>
match crepSem.evaluate(p,st)with
| (Some(crepSem.Exception ex),u) =>if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0
|_=>0 end
|_=>0 end)
|_,_=> (0,0)end.
Definition loop_grade(body more:crepSem.state a F ->N)e c(s:crepSem.state a F) :=
match crepSem.eval s e with
|Some(panSem.Word w) =>
if negb(bool_decide(w=n2w 0))then
if crepSem.clock s=? 0 then 0 else
let st:=crepSem.dec_clock s in
let '(r,u):=crepSem.evaluate(c,st)in
comparison_cost e+body st+YHT r(more u)
else comparison_cost e+2
|_=>0 end.
Fixpoint grade_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=
match p with
|crepLang.Dec v e q=>YakR s v e(grade_layer lower q)
|crepLang.Seq q r=>sequence_price q s(grade_layer lower q s) (grade_layer lower r)
|crepLang.If e q r=>Ylnx s e q r(grade_layer lower q s) (grade_layer lower r s)
|crepLang.While e q=>loop_grade(grade_layer lower q) (lower p)e q s
|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAB k hc
|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel:nat) :grader:=
match fuel with
|Datatypes.O=>grade_layer(fun _ _=>0)
|Datatypes.S n=>grade_layer(execution_grade n)end.
Definition crep_steps p(s:crepSem.state a F) :=execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower:grader)s k name es:
(forall p st,crepSem.clock st<crepSem.clock s ->simulation_within p st(lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAB k hc).
Proof.
intros small. destruct(call_parts lower s k name es)as[bc hc]eqn:parts.
apply reachable_call_simulation.
- intros p st(args&ns&A&L&fuel& ->).
unfold call_parts in parts;rewrite A,L in parts.
pose proof fuel as positive;apply N.eqb_neq in fuel;rewrite fuel in parts;injection parts as<- _.
apply small;cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals];lia.
- intros rts eid h p st u -> (args&ns&A&L&fuel& ->)run.
unfold call_parts in parts;rewrite A,L in parts;pose proof fuel as positive;apply N.eqb_neq in fuel.
rewrite fuel,run in parts;unfold bool_decide in parts;destruct(decide(eid=eid)); [|congruence].
injection parts as _<-. apply small. pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]in*;lia.
Qed.
Lemma layer_sound(lower:grader)cap:
(forall p st,crepSem.clock st<cap ->simulation_within p st(lower p st)) ->
forall p s,crepSem.clock s<=cap ->simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;
try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;
pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply branch_simulation; [apply IHp1|apply IHp2];assumption.
- apply(while_step e p(lower(crepLang.While e p)) (grade_layer lower p)).
+intros;apply IHp;cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock];lia.
+intros guard. unfold loop_grade;rewrite guard;unfold bool_decide;destruct(decide(n2w 0=n2w 0)); [cbn;lia|congruence].
+intros w r st guard nw fuel run;split.
*unfold loop_grade;rewrite guard. unfold bool_decide;destruct(decide(w=n2w 0)); [congruence|].
pose proof fuel as positive;apply N.eqb_neq in fuel;cbn[negb];rewrite fuel,run;lia.
*intros _;apply small;pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock]in*;lia.
- pose proof(call_grade_sound lower s o f es ltac:(intros;apply small;lia))as K. destruct(call_parts lower s o f es);exact K.
Qed.
Lemma execution_grade_sound fuel p s: (N.to_nat(crepSem.clock s)<=fuel)%nat ->
simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s:simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End QdsI.

Module QdsJ.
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
Import Qdqk QdsG Qdru QdsI.
Section Free.
Context {a:N} {F:Type}.
Definition rebate(p:crepLang.prog a):N:=match p with crepLang.Tick|crepLang.Seq crepLang.Tick crepLang.Tick=>1|_=>0 end.
Fixpoint free_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=
match p with
|crepLang.Dec v e q=>YakR s v e(free_layer lower q)
|crepLang.Seq q r=>sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r)
|crepLang.If e q r=>Ylnx s e q r(free_layer lower q s) (free_layer lower r s)
|crepLang.While e q=>loop_grade(free_layer lower q) (lower p)e q s
|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAB k hc
|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel:nat) :grader:=
match fuel with
|Datatypes.O=>free_layer(fun _ _=>0)
|Datatypes.S n=>free_layer(free_grade n)end.
Definition free_steps p(s:crepSem.state a F) :=free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End QdsJ.

Module QdsK.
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
Import Qdqk QdsG QdsI.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import QdsJ.
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=
match p with
|crepLang.Tick=>1+(post-rate)
|crepLang.Dec _ e q=>comparison_cost e+seg q post
|crepLang.Seq q r=>seg q(seg r post)-rebate q
|crepLang.If e q r=>comparison_cost e+N.max(seg q(post+1)) (seg r(post+1))
|crepLang.While e q=>comparison_cost e+2+N.max rate post
|crepLang.Call k name es=>comparisons es+match k with
|None=>fee name-rate|Some(_,None)=>(1+fee name+(post-rate)-rate) |Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end
|crepLang.Return es=>comparisons es+rate
|crepLang.Raise _=>0
|crepLang.Break _|crepLang.Continue _=>rate
|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with
|crepLang.Tick=>true|crepLang.Seq x y=>ticks_only x&&ticks_only y|_=>false end.
Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with
|crepLang.Tick=>rate-post
|crepLang.Seq x y=>surplus x(seg y post)+(if ticks_only x then surplus y post else 0)
|crepLang.Dec _ _ x=>surplus x post
|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p:crepLang.prog a) :N:=
match p with
|crepLang.Dec _ _ q=>cycles q
|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h
|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
invoice name p<=fee name/\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->
crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+injection E as<- <-;exact(IHp1 _ _ _ L A G).
+exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as<- _;congruence.
Qed.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,
crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
g p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:
table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
free_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn[free_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;congruence. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok ltac:(intros ->;injection E as<- _;congruence))as bound.
unfold invoice in base_p.
assert(paid:N.of_nat(entry_fee name)+lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YAB due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok nt)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Ylny lower p(s:crepSem.state a F)o st:
crepSem.evaluate(p,s)=(o,st) ->
rebate p<=free_layer lower p s \/o=Some crepSem.TimeOut.
Proof.
destruct p;try solve[intros;left;apply N.le_0_l|intros;left;apply N.le_refl].
destruct p1;try solve[intros;left;apply N.le_0_l].
destruct p2;try solve[intros;left;apply N.le_0_l].
intro A;cbn[free_layer];unfold sequence_price.
rewrite crepSem.evaluate_eqn in A;cbn[crepSem.evaluate_body]in A;rewrite crepSem.fcl_evaluate in A.
rewrite crepSem.evaluate_eqn in A|-*;cbn[crepSem.evaluate_body]in A|-*.
destruct(crepSem.clock s=?0);[right;injection A;auto|left;apply N.le_refl].
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
free_layer lower p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;
try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all:cbn[surplus seg free_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakR. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(Ylny lower _ _ _ _ A)as Disc.
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay ltac:(intros ->;injection E as<- _;congruence))as left.
destruct o as[o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros[= ->];injection E as<- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as<- <-;cbn[due]in*;destruct Disc;try congruence;lia. }
destruct(ticks_only p1).
all:destruct Disc;[|discriminate];cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold Ylnx. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T;rewrite E;
[specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];
destruct outcome as[[| | | | | | ]|];cbn[due]in*;lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok ltac:(intros ->;injection E as<- _;congruence))as body_bound.
assert(paid:comparison_cost e+free_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHT due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+congruence.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End QdsK.

Module QdsL.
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
Import Qa4K Qdqk QdsI QdsK.
Definition guest_entry_grade input mem k:=crep_steps(crepLang.Call None(strlit "main") [])
(YID(crepSem.set_clock k(YDC input mem))).
End QdsL.

Module QdsM.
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
 
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=
match p with
|crepLang.Dec _ e q=>comparison_cost e+seg q post
|crepLang.Seq q r=>seg q(seg r post)
|crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1
|crepLang.While e q=>comparison_cost e+2+N.max rate post
|crepLang.Call k name es=>comparisons es+match k with
|None=>fee name-rate|Some(_,None)=>1+(fee name+(post-rate)-rate) |Some(_,Some(_,h))=>3+(fee name+N.max(post-rate) (seg h post)-rate)end
|crepLang.Return es=>comparisons es+rate
|crepLang.Raise _=>0
|crepLang.Break _|crepLang.Continue _=>rate
|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=
match p with
|crepLang.Dec _ _ q=>cycles q
|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h
|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
seg p 0<=fee name/\ cycles p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,
crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->
g p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:
table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->
grade_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YAB due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YAB due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->
grade_layer lower p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;
try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[eapply call_segment;eassumption].
all:cbn[seg grade_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakR. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o as[o|]; [destruct o;injection E as<- <-;cbn[due]in*;lia|]. cbn[due]in left.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok). replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ post C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ post C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHT due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End QdsM.

Module QdsN.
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
Import Qa4K QdsM.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))FrontendCrep.crep.
Definition fee_step r(f:funname->N):=
let m:=alist_to_fmap(List.map(fun p=>(fst p,seg f r(snd p)0))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee28:=fees 28 8.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=
andb(N.leb(seg f 28(snd p)0) (f(fst p))) (N.leb(cycles f 28(snd p))28).
Lemma checked_table:List.forallb(entry_ok fee28)prgs=true/\ fee28(strlit "main")<=28.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate28:table_rate fee28 28(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP FrontendCrep.crep name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
Theorem guest_entry_grade_bound input mem k r u:
crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YDC input mem))=(r,u) ->
r<>Some crepSem.Error ->guest_entry_grade input mem k<=28*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YDC input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YID s)=(r,YID u))in run.
pose proof(crep_steps_bound fee28 28 _ rate28(crepLang.Call None(strlit "main") []) (YID s)r(YID u))as B.
assert(C:crepSem.code(YID s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold YID;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YDC input mem)).
rewrite Yakm;reflexivity. }
specialize(B C(N.le_0_l _)run ok).
assert(Z:seg fee28 28(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee28(strlit "main")-28)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QdsN.

Module QdsO.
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
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t:state a c ffi_t.
Definition allowance(b:bool)(r:option(result a)):N:=if b&&negb(bad_fun_return r)then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct(_&&_);lia. Qed.
Lemma known_regs(s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N(word_loc a))p:valid sizes s ->find_code d rr(code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(Ylmn sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(Ylmn sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space(t:state a c ffi_t) :set_stack_space(stack_space t)t=t.
Proof. destruct t;reflexivity. Qed.
Lemma related_clock i s t:state_rel i s t ->clock t=clock s.
Proof. intros(cd&_& -> &_);reflexivity. Qed.
Ltac raw_bound:=
try solve[apply N.le_0_l];
try match goal with H:2*_<=_+allowance true ?r|-_=>pose proof(allowance_cap true r)end;
try match goal with H:2*_<=_+allowance(negb ?d) ?r|-_=>pose proof(allowance_cap(negb d)r)end;
try match goal with H:2*_<=_+allowance ?z NONE|-_=>replace(allowance z NONE)with 0 in H by(destruct z;reflexivity)end;
repeat match goal with H:state_rel ?i ?u ?v|- _=>
let X:=fresh in pose proof(related_clock i u v H)as X;clear H end;
repeat match goal with H:evaluate(_,?u)=(_,?v) |- _=>
let X:=fresh in pose proof(evaluate_clock _ _ _ _ H)as X;clear H end;
unfold dec_clock,empty_env in*;stk_fields;cbn[clock set_code set_clock set_stack_space set_var set_regs]in*;lia.
Definition raw_post(b:bool) (i:spt N) (r:option(result a)) (s1 t:state a c ffi_t) (q:prog a) :Prop:=
exists ck t1 k1,
2*ck<=clock t-clock s1+allowance b r/\ state_rel i s1 t1/\
evaluate(q,set_clock(clock t+ck)t) = (r,set_stack_space k1 t1) /\
(r<>SOME TimeOut/\ r<>SOME(Halt(Word(n2w 2))) ->k1=stack_space t1).

Lemma simple_price b i(p:prog a)s t r s1:
simple p=true ->evaluate(p,s) = (r,s1) ->state_rel i s t ->raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct(state_rel_inv _ _ _ Hr)as(c0& -> &Hr').
destruct(evaluate_simple_set_code p s r s1 c0 Hs He)as[Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r,set_clock_clock,E. f_equal.
- intros _;reflexivity.
Qed.
Lemma same_code_price b i(q:prog a)s s1 c0 r:
state_rel i s(set_code c0 s) ->code s1=code s ->
evaluate(q,set_code c0 s) = (r,set_code c0 s1) ->
raw_post b i r s1(set_code c0 s)q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r,set_clock_clock,E. reflexivity.
- intros _;reflexivity.
Qed.
Theorem raw_simulation:forall(x:prog a*state a c ffi_t)t i r s1,
evaluate x= (r,s1) ->r<>SOME Error ->state_rel i(snd x)t ->forall b,valid sizes(snd x) ->legal sizes b(fst x)=true ->
raw_post b i r s1 t(comp_top i(fst x)) /\ raw_post b i r s1 t(comp i(fst x)).
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Hrel b V Legal;cbn[fst snd]in*.
destruct(simple p)eqn:Hs.
{ destruct(simple_comp i p Hs)as[E1 E2];rewrite E1,E2;split;eapply simple_price;eauto. }
destruct p;try discriminate Hs;cbn[legal]in Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct o as[[rh[lr[l1 l2]]]|].
2: {  
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (Call NONE s0 o0))by(split;exact G).
destruct(find_code s0(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' &Oi' &Ef').
destruct(negb(bool_decide(o0=NONE)))eqn:Eh; [injection He as<- <-;congruence|].
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Eh,Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(prog0,dec_clock s) (Call NONE s0 o0,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(known_regs s _ _ _ V Ef))as[(ck&t1&k1&Bk1&R&E&K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',Eh,clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate,E,Eb. reflexivity. }
set(h' :=match o0 with None=>None|Some(p2, (k1,k2)) =>Some(comp i p2, (k1,k2))end).
enough(G:raw_post b i r s1(set_code cd s) (Call(Some(comp i rh, (lr, (l1,l2))))s0 h'))
by(assert(Hc:comp i(Call(Some(rh, (lr, (l1,l2))))s0 o0) =
Call(Some(comp i rh, (lr, (l1,l2))))s0 h')
by(subst h';destruct o0 as[[? [? ?]]|];reflexivity);
cbn[comp_top];rewrite Hc;split;exact G).
destruct(find_code s0(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' &Oi' &Ef').
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock(set_var lr(Loc l1 l2)s)))as[res s2]eqn:Ev.
assert(Hres:res<>SOME Error)by(intros ->;injection He as<- <-;congruence).
assert(Hcs:clock(dec_clock(set_var lr(Loc l1 l2)s)) <clock s)
by(unfold dec_clock;rewrite clock_set_clock';change(clock(set_var lr(Loc l1 l2)s))with(clock s);lia).
assert(Hlt:eval_lt(prog0,dec_clock(set_var lr(Loc l1 l2)s)) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))
by(apply eval_lt_clock;exact Hcs).
assert(Hd:state_rel i' (dec_clock(set_var lr(Loc l1 l2)s)) (set_code cd(dec_clock(set_var lr(Loc l1 l2)s))))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s2 Ev Hres Hd true V(known_regs s _ _ _ V Ef))as[(ck&t1&k1&Bk1&R&E&K)_].
cbn[fst FST]in E;autorewrite with stkcode in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(O2:state_ok i(code s2))
by(apply(state_ok_mono _(code(dec_clock(set_var lr(Loc l1 l2)s)))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))]).
assert(R' :state_rel i s2 t1)by(apply(state_rel_reindex i'); [exact R|exact O2]).
 
assert(Tcall:forall ck',evaluate(Call(Some(comp i rh, (lr, (l1,l2))))s0 h',
set_clock(clock(set_code cd s) +ck') (set_code cd s)) =
match evaluate(comp_top i' prog0,set_code cd(set_clock(clock(dec_clock(set_var lr(Loc l1 l2)s)) +ck')
(dec_clock(set_var lr(Loc l1 l2)s))))with
| (SOME(Result x),s3) =>
if negb(bool_decide(x=Loc l1 l2))then(SOME Error,s3)else evaluate(comp i rh,s3)
| (SOME(Exception x),s3) =>
match h' with
|NONE=> (SOME(Exception x),s3)
|SOME(h, (l1,l2)) =>if negb(bool_decide(x=Loc l1 l2))then(SOME Error,s3)else evaluate(h,s3)
end
| (NONE,s3) => (SOME Error,s3)
| (SOME(Break _),s3) => (SOME Error,s3)
| (SOME(Continue _),s3) => (SOME Error,s3)
| (res,s3) => (res,s3)
end).
{ intros ck'. rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',clock_set_clock'.
replace(clock s+ck' =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as[[x|x|n|n|w| |f|]|];try(injection He as<- <-;congruence);try congruence.
+  
destruct(bool_decide(x=Loc l1 l2))eqn:Ex;cbn[negb]in He; [|injection He as<- <-;congruence].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2:eval_lt(rh,s2) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr R' b(Ylmm sizes _ _ _ _ Ev V) (proj1(andb_prop _ _ Legal)))as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:SOME(Result x) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3,Ex. exact E2.
+  
subst h'. destruct o0 as[[h[k1' k2']]|];cbn beta iota in He|- *.
*destruct(bool_decide(x=Loc k1' k2'))eqn:Ex;cbn[negb]in He; [|injection He as<- <-;congruence].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2:eval_lt(h,s2) (Call(Some(rh, (lr, (l1,l2))))s0(Some(h, (k1',k2'))),s))
by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr R' b(Ylmm sizes _ _ _ _ Ev V) (proj2(andb_prop _ _ Legal)))as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:SOME(Exception x) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3. cbn beta iota. rewrite Ex. exact E2.
*injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
+injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall,E. reflexivity.
-  
pose proof(andb_prop _ _(proj2(andb_prop _ _ Legal)))as[LeftP RightP].
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p1,s))as[res s']eqn:Ev.
assert(Hlt1:eval_lt(p1,s) (Seq p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(GA:raw_post b i r s1(set_code cd s) (Seq(comp i p1) (comp i p2))).
{ destruct res as[res0|].
- injection He as<- <-.
destruct(IH _ Hlt1 _ i _ _ Ev Hr Hr' b V LeftP)as[_(ck&t1&k1&Bk1&R&E&K)].
exists ck,t1,k1;split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn[FST fst]in E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E. reflexivity.
- destruct(IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate)Hr' b V LeftP)as[_(ck&t1&k1&Bk1&R&E&K)].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
cbn[FST fst]in E;rewrite with_stack_space in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(Hlt2:eval_lt(p2,s') (Seq p1 p2,s)).
{ destruct(N.eq_dec(clock s') (clock s))as[Ec|Ec];
[right;split; [exact Ec|cbn[psize fst];lia]|left;cbn[snd];lia]. }
destruct(IH _ Hlt2 _ i r s1 He Hr R b(Ylmm sizes _ _ _ _ Ev V)RightP)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[FST fst]in E2.
exists(ck+ck2),t2,k2;split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt: @NONE(result a) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3. exact E2. }
split; [cbn[comp_top];exact GA|].
cbn[comp];unfold comp_seq.
destruct(dest_case p1 p2)as[[k dest]|]eqn:Edc; [|exact GA].
destruct(sptree.lookup dest i)as[l|]eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as[-> ->]. clear GA Hlt1.
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(O _ _ Eli)as[q Eq].
destruct(L _ _ Eq)as(i' &Oi' &Eq'). cbn[comp_top comp]in Eq'.
 
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(use_stack s)eqn:Eus;cbn[negb]in Ev; [|injection Ev as<- <-;injection He as<- <-;congruence].
destruct(LENGTH(stack s) <? stack_space s+k)eqn:Elen;
[injection Ev as<- <-;injection He as<- <-;congruence|].
injection Ev as<- <-. apply N.ltb_ge in Elen.
 
rewrite evaluate_eqn in He;cbn[evaluate_body find_code]in He.
change(code(set_stack_space(stack_space s+k)s))with(code s)in He.
rewrite Eq, (proj2(bool_decide_spec(@NONE(prog a* (N*N)) =NONE))eq_refl)in He. cbn[negb]in He.
change(clock(set_stack_space(stack_space s+k)s))with(clock s)in He.
set(s'' :=set_stack_space(stack_space s+k)s)in He.
assert(Hcd:forall X:state a c ffi_t,code X=cd ->sptree.lookup dest(code X) =SOME(Seq(StackAlloc l) (comp i' q)))
by(intros X ->;exact Eq').
destruct(clock s=? 0)eqn:Ez.
{  
injection He as<- <-. apply N.eqb_eq in Ez.
destruct(l=? k)eqn:E1; [|destruct(l<? k)eqn:E2].
- exists 0, (set_code cd(empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+rewrite N.add_0_r,set_clock_clock;erewrite ev_rawcall by(apply Hcd;reflexivity).
stk_fields;rewrite Ez;reflexivity.
+intros[H _];congruence.
- apply N.ltb_lt in E2.
exists 0, (set_code cd(empty_env s'')), (stack_space s+ (k - l)). split; [raw_bound|]. split; [|split].
+apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_none _ _ _ _(ev_stackfree(k - l) (set_code cd s)Eus ltac:(stk_fields;lia))).
erewrite ev_rawcall by(apply Hcd;reflexivity). stk_fields;rewrite Ez;reflexivity.
+intros[H _];congruence.
- exists 0, (set_code cd(empty_env s'')), (stack_space s). split; [raw_bound|]. split; [|split].
+apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_some _ _ _(empty_env(set_code cd s))TimeOut)
by(rewrite ev_tick;stk_fields;rewrite Ez;reflexivity).
reflexivity.
+intros[H _];congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite(evaluate_eqn(Seq(StackAlloc l)q))in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
rewrite(ev_stackalloc l(dec_clock s'')Eus)in He.
replace(stack_space(dec_clock s''))with(stack_space s+k)in He by reflexivity.
destruct(stack_space s+k<? l)eqn:Ea.
{  
cbn beta iota in He;cbn[bad_fun_return]in He. injection He as<- <-.
apply N.ltb_lt in Ea.
replace(l=? k)with false by(symmetry;apply N.eqb_neq;lia).
replace(l<? k)with false by(symmetry;apply N.ltb_ge;lia).
exists 0, (set_code cd(empty_env(dec_clock s''))), (stack_space s). split; [raw_bound|]. split; [|split].
+apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_none _ _ _(dec_clock(set_code cd s)))
by(rewrite ev_tick;replace(clock(set_code cd s) =? 0)with false
by(symmetry;apply N.eqb_neq;exact Ez);reflexivity).
rewrite(ev_seq_some _ _ _(empty_env(dec_clock(set_code cd s))) (Halt(Word(n2w 2))))
by(rewrite ev_stackalloc by exact Eus;
replace(stack_space(dec_clock(set_code cd s)) <? l - k)with true
by(symmetry;apply N.ltb_lt;unfold dec_clock;stk_fields;lia);
reflexivity).
reflexivity.
+intros[_ H];congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set(s3:=set_stack_space(stack_space s+k - l) (dec_clock s''))in He.
destruct(evaluate(q,s3))as[res2 s4]eqn:Eq3.
destruct(bad_fun_return res2)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hc3:clock s3=clock s - 1)by reflexivity.
assert(Hlt3:eval_lt(q,s3) (Seq(StackFree k) (Call NONE(inl dest)NONE),s))
by(apply eval_lt_clock;rewrite Hc3;lia).
assert(Hd3:state_rel i' s3(set_code cd s3))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
pose proof(proj1 V _ _ Eq)as Safe.
unfold Ylml in Safe;cbn[legal]in Safe.
assert(BodyOk:legal sizes(negb(receives dest))q=true).
{ destruct(receives dest);cbn in Safe|-*;repeat rewrite Bool.andb_true_iff in Safe;tauto. }
destruct(IH _ Hlt3 _ i' res2 s4 Eq3 Hr Hd3(negb(receives dest))V BodyOk)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[FST fst]in E2. autorewrite with stkcode in E2.
assert(R2' :state_rel i s4 t2).
{ apply(state_rel_reindex i'); [exact R2|].
apply(state_ok_mono _(code s3)); [exact O|exact(proj2(evaluate_mono _ _ _ _ Eq3))]. }
destruct(l=? k)eqn:E1; [apply N.eqb_eq in E1;subst l|destruct(l<? k)eqn:E2'].
+exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by(apply Hcd;reflexivity).
replace(clock(set_clock(clock(set_code cd s) +ck2) (set_code cd s)) =? 0)with false
by(symmetry;apply N.eqb_neq;stk_fields;lia).
replace(dec_clock(set_clock(clock(set_code cd s) +ck2) (set_code cd s)))
with(set_code cd(set_clock(clock s3+ck2)s3)).
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+apply N.ltb_lt in E2'.
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with|- context[evaluate(Seq(StackFree ?n) ?p2, ?X)] =>
rewrite(ev_seq_none _ p2 X _(ev_stackfree n X Eus
ltac:(unfold set_clock,set_code;cbn[stack_space stack];lia)))end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with|- context[(clock ?X=? 0)] =>
replace(clock X=? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with|- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3+ck2)s3))end.
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+apply N.ltb_ge in E2'. assert(Hlk:k<l)by(apply N.eqb_neq in E1;lia).
assert(Ad:allowance b res2=1/\ allowance(negb(receives dest))res2=0).
{ pose proof(proj1(andb_prop _ _ Legal))as Edge;unfold Ylmk in Edge.
cbn[dest_case]in Edge.
destruct(lookup dest sizes)as[sz|]eqn:Sz;[|discriminate].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as[[Z _]_];apply N.eqb_eq in Z;subst sz.
rewrite N.leb_gt in* ||idtac.
destruct(l<=?k)eqn:Lt;[apply N.leb_le in Lt;lia|].
destruct b,(receives dest);try discriminate Edge;unfold allowance;rewrite Eb;auto. }
exists(ck2+1),t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
rewrite(ev_seq_none _ _ _(dec_clock(set_clock(clock(set_code cd s) + (ck2+1)) (set_code cd s))))
by(rewrite ev_tick;replace(clock(set_clock(clock(set_code cd s) + (ck2+1)) (set_code cd s)) =? 0)
with false by(symmetry;apply N.eqb_neq;stk_fields;lia);reflexivity).
match goal with|- context[evaluate(Seq(StackAlloc ?n)_, ?X)] =>
rewrite(ev_seq_none _ _ _(set_stack_space(stack_space X - n)X))
by(rewrite ev_stackalloc by exact Eus;
replace(stack_space X<? n)with false by(symmetry;apply N.ltb_ge;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[stack_space];lia);
reflexivity)end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with|- context[(clock ?X=? 0)] =>
replace(clock X=? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with|- context[evaluate(comp i' q,dec_clock ?X)] =>
replace(dec_clock X)with(set_code cd(set_clock(clock s3+ck2)s3))end.
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[x|]eqn:Ex; [|injection He as<- <-;congruence].
destruct(get_var_imm r0 s)as[y|]eqn:Ey; [|injection He as<- <-;congruence].
cbn[comp_top comp].
destruct(wordSem.word_cmp c0 x y)as[[|]|]eqn:Ec; [| |injection He as<- <-;congruence];
[assert(Hlt:eval_lt(p1,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)
|assert(Hlt:eval_lt(p2,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)];
(destruct(IH _ Hlt(set_code cd s)i r s1 He Hr Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto))as[_(ck&t1&k1&Bk1&R&E&K)];
enough(G:raw_post b i r s1(set_code cd s) (If c0 n r0(comp i p1) (comp i p2)))by(split;exact G);
exists ck,t1,k1;split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn;cbn[evaluate_body];
rewrite get_var_set_clock,get_var_imm_set_clock,get_var_set_code,get_var_imm_set_code,Ex,Ey,Ec;
exact E).
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (Loop(comp i p)))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
destruct(evaluate(p,s))as[res s']eqn:Ev.
assert(Hlt:eval_lt(p,s) (Loop p,s))by(apply eval_lt_psize;cbn[psize];lia).
assert(Hres:res<>SOME Error)by(intros ->;cbn in He;injection He as<- <-;congruence).
destruct(IH _ Hlt _ i res s' Ev Hres Hr' b V Legal)as[_(ck&t1&k1&Bk1&R&E&K)].
cbn[fst FST]in E.
assert(Ax:allowance b(exit_loop res)=allowance b res).
{ destruct res as[[| |n| | | | |]|];try reflexivity;cbn[exit_loop];destruct(n=?0);reflexivity. }
destruct(cont_loop res)eqn:Ecl.
2: { injection He as<- <-. exists ck,t1,k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl;reflexivity.
- intros[H1 H2];apply K;split;intros ->; [apply H1|apply H2];reflexivity. }
assert(NoPay:allowance b res=0)by(destruct(cont_loop_IMP res Ecl)as[->| ->];destruct b;reflexivity).
assert(Hk:k1=stack_space t1)
by(apply K;destruct(cont_loop_IMP res Ecl)as[->| ->];split;discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as(cd1&D1&Et1&O1&L1).
destruct(clock s' =? 0)eqn:Ez.
{ injection He as<- <-. exists ck, (empty_env t1), (stack_space(empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1;rewrite empty_env_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E,Ecl.
replace(clock t1)with(clock s')by(subst t1;reflexivity). rewrite Ez,with_stack_space;reflexivity.
- intros[H _];congruence. }
apply N.eqb_neq in Ez.
assert(Hcl:clock s' <=clock s)by exact(evaluate_clock _ _ _ _ Ev).
assert(Hlt2:eval_lt(STOP(Loop p),dec_clock s') (Loop p,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i(dec_clock s') (dec_clock t1))
by(subst t1;rewrite dec_clock_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity).
destruct(IH _ Hlt2 _ i r s1 He Hr Hd b(Ylmm sizes _ _ _ _ Ev V)Legal)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2;unfold STOP in E2;cbn[comp]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:res<>SOME TimeOut)by(destruct(cont_loop_IMP res Ecl)as[->| ->];discriminate).
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3,Ecl,clock_set_clock'.
assert(Hc1:clock t1=clock s')by(subst t1;reflexivity).
replace(clock t1+ck2=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by lia. unfold STOP;exact E2.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (JumpLower n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[[x|]|]eqn:Ex;try(injection He as<- <-;congruence).
destruct(get_var n0 s)as[[y|]|]eqn:Ey;try(injection He as<- <-;congruence).
destruct(word_cmp Lower x y)eqn:Ec.
2: { injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;
rewrite Ex,Ey,Ec;reflexivity. }
cbn[find_code]in He.
destruct(sptree.lookup n1(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' &Oi' &El').
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite Ex,Ey,Ec.
cbn[find_code];rewrite El',Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(prog0,dec_clock s) (JumpLower n n0 n1,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(Ylmn sizes s _ _ V El))as[(ck&t1&k1&Bk1&R&E&K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite ?get_var_set_clock,Ex,Ey,Ec.
cbn[find_code];rewrite El',clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (StoreConsts n n0 o))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(negb(use_store s))eqn:E1; [injection He as<- <-;congruence|].
destruct(negb(use_alloc s) &&IS_SOME o)%bool eqn:E2; [injection He as<- <-;congruence|].
destruct(check_store_consts_opt n n0 o(code s))eqn:E3;cbn[negb]in He; [|injection He as<- <-;congruence].
destruct(store_const_sem n n0 s)as[r' s']eqn:E4;injection He as -> ->.
apply same_code_price; [exact Hr'|apply(store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite E1,E2.
replace(check_store_consts_opt n n0 o cd)with true.
+cbn[negb];rewrite E4;reflexivity.
+symmetry;destruct o as[m|]; [|reflexivity]. cbn[check_store_consts_opt]in E3|- *.
apply bool_decide_spec in E3;apply bool_decide_spec.
destruct Hr' as(c1&_&Ec1&_&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ E3)as(i' &_& ->). reflexivity.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (LocValue n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(classical_dec(loc_check(code s) (n0,n1)))as[Hl|]; [|injection He as<- <-;congruence].
injection He as<- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
destruct(classical_dec(loc_check cd(n0,n1)))as[_|Hn]; [reflexivity|exfalso;apply Hn].
destruct Hr' as(c1&D&Ec1&_&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct Hl as[[->Hd]|(m&e&Hm&Hin)]; [left;split; [reflexivity|rewrite D;exact Hd]|].
right. destruct(L _ _ Hm)as(i' &_&Hm'). exists m, (comp_top i' e);split; [exact Hm'|].
rewrite(proj2(get_labels_comp i' e));exact Hin.
-   discriminate Legal.
-  
destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (RawCall n))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(sptree.lookup n(code s))as[prog0|]eqn:El; [|injection He as<- <-;congruence].
destruct(dest_Seq prog0)as[[x body]|]eqn:Eds; [|injection He as<- <-;congruence].
assert(prog0=Seq x body)as ->by(destruct prog0;cbn in Eds;congruence).
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
destruct(L _ _ El)as(i' &Oi' &El'). cbn[comp_top]in El'.
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite Ez;reflexivity. }
apply N.eqb_neq in Ez.
destruct(evaluate(body,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(body,dec_clock s) (RawCall n,s))
by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))
by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(proj2(andb_prop _ _(proj2(andb_prop _ _(Ylmn sizes s _ _ V El))))))as[_(ck&t1&k1&Bk1&R&E&K)].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite El';cbn[dest_Seq];rewrite clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds(s:state a c F)start k r u:
ALL_DISTINCT(MAP FST ds) ->code s=fromAList ds ->
valid(collect_info ds LN)s ->
evaluate(Call None(inl start)None,set_clock k s)=(r,u) ->r<>Some Error ->
exists fuel v,2*fuel<=3*k/\
evaluate(Call None(inl start)None,set_clock fuel(set_code(fromAList(compile ds))s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc V E Hr.
set(i:=collect_info ds LN).
assert(Hrel:state_rel i(set_clock k s) (set_clock k(set_code(fromAList(compile ds))s))).
{ exists(fromAList(compile ds)). split; [|split; [reflexivity|split]].
- change(code(set_clock k s))with(code s);rewrite Hc;apply domain_fromAList_compile.
- change(code(set_clock k s))with(code s);rewrite Hc;apply state_ok_collect_info;exact HD.
- change(code(set_clock k s))with(code s);rewrite Hc. intros n b Hn.
exists i;split; [apply state_ok_collect_info;exact HD|].
rewrite sptree.lookup_fromAList in Hn|- *. unfold compile;fold i.
rewrite ALOOKUP_MAP;cbv beta;rewrite Hn;reflexivity. }
destruct(raw_simulation i(Call NONE(inl start)NONE,set_clock k s)_ i r u E Hr Hrel false V eq_refl)
as[(ck&t1&k1&B&R&run&_)_].
exists(k+ck),(set_stack_space k1 t1). change(2*ck<=k-clock u+0)in B. split; [lia|].
split; [exact run|]. destruct R as(cd&_& -> &_);reflexivity.
Qed.
End QdsO.

Module QdsP.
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

Definition ds:=snd(snd(snd Stack.stackResult)).
Definition idx:=collect_info ds LN.
Import Qdqw.
Definition approved:=List.forallb(fun t=>Ylml idx(fst t) (snd t))ds.
Eval vm_compute in List.map fst(List.filter(fun t=>negb(Ylml idx(fst t) (snd t)))ds).
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
End QdsP.

Module QdsQ.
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
Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=2*n+10/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(Qdqu.priced_entry ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens
Ylmj eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))
as(extra&v&z&cost&exec&nz1&nz2&post).
change(extra<=k+10)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.


Theorem guest_half_entry {c} (t:stackSem.state 64 c HostMemory)k r u:
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error ->
exists fuel v,2*fuel<=3*k/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,
stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok. rewrite<- RawCalls.rawCalls_eq.
eapply QdsO.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof QdsP.approved_ok as G.
unfold QdsP.approved in G;rewrite List.forallb_forall in G.
exact(G(d,p)H).
Qed.
Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=3*n+15/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)
as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(guest_half_entry t k _ u codeT Empty run ok)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->
let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in
stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=3*n+15/\
stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)
as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(YalQ rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:
let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in
let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed:=stack_namesProof.make_init YOm(fromAList StackRemoval.removed)rename_oracle s in
let before:=stack_removeProof.make_init_any YHc YCy bm space oracle false(asm.addr_offset ac)YyH(fromAList StackAllocation.allocated)removed in
let t:=guest_raw_input co before in
stack_removeProof.discharge_these false(asm.addr_offset ac)YHc YCy YyH bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList StackNames.renamed ->compile_oracle s=(I ## (stack_names.compile YOm ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->
Yhtg allocated out events n ->
exists fuel wr v,fuel<=3*n+15+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YS5(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YS5 raw).
{ apply YalU;[apply YalS,guest_allocation_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply YalV;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YS5(regs raw)raw=before).
{ apply YalT; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold YS5;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YS5(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)
as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QdsQ.

Module QdsR.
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
Import QcIE.

Import QcIF QcIU QcIb QcIc QcIV.


 
Import QcIf QcJ2 QcJ3 QcJ4 QdsQ.
Theorem word_renamed_runs:forall n,word_inputs n ->renamed_run_budget(3*n+15+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k&r&u&bound&E&outcome&trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=3*n+15+1/\
stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
YT1 wr out/\ events=io_events(stackSem.ffi v)).
2:{ destruct goal as(fuel&wr&v&B&E1&O&_);exists fuel;split;[exact B|exists wr,v;exact(conj E1 O)]. }
apply(renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs[]w
(named_start input ms)out events n).
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- change(state_rel.state_rel ac CompilerConfig.regs 0 0(wordSem.set_code(fromAList WordPipeline.optimized)w) (compiled_stack_start input ms) []0).
exact(eq_ind_r(fun a=>state_rel.state_rel ac CompilerConfig.regs 0 0 a(compiled_stack_start input ms) []0) (installed_word_stack_relation input ms R)restored).
- exact(eq_ind_r(fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location)safe restored).
- rewrite restored. exact cost.
Qed.
End QdsR.

Module QdsS.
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

Import QcIE QcIY QcIZ QcIa.

 
Lemma loop_budget_at_clock input mem target_mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YDC input mem)) ->
Yhuv input out cap ->sourceBehaviour input=Terminate out events ->
exists fuel r u,fuel<=29*SUC cap/\
loopSem.evaluate(loopLang.Call None(Some first_name) []None,Yakr input mem fuel target_mem)=(r,u) /\
Yaks r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Yhuy input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QdsN.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)
as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.

Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDC input mem)) ->
loop_to_wordProof.state_rel(Yakr input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
Yhuv input out cap ->sourceBehaviour input=Terminate out events ->
exists k r u,k<=29*SUC cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\
YT1 r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=Yakr input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)
r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[Yaks]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YDC input mem)) ->
loop_to_wordProof.state_rel(Yakr input mem(wordSem.clock w) (wordSem.memory w))w ->
lookup 0(wordSem.locals w)=Some(Loc 1 0) ->
wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->
Yhuv input out cap ->sourceBehaviour input=Terminate out events ->
exists k r u,k<=29*SUC cap/\
wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,
wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\
YT1 r out/\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)
as(k&r&u&budget&run&answer&events_ok).
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)
as(v&compiled&clk&trace&depth).
exists k,r,v;split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.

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
Import QcIE.

Import QcIF QcIU QcIb QcIc QcIV.



Import QcIf QcJ2 QcJ3 QcIY.

 
Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->Yhuv input out C.

Theorem clock_word_inputs C:covered_clock C ->word_inputs(29*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YS5));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y21 w out events C YalZ
(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.

Import QdsR.
End QdsS.

Module QdsT.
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
Import Qa4K QcIY QcIZ Qdr5 Qdr6 QdsF Qdqk QdsI QdsL.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=
FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Ylmu).
Proof.
apply fmap_ext;intro f;unfold billed,Ylmu;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem loop_run_at_clock input mem target_mem out events cap(base:N) :
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
mem_rel mem target_mem(crepSem.memaddrs(YDC input mem)) ->
Yhuv input out cap ->sourceBehaviour input=Terminate out events ->
let k:=SUC cap in
exists ck r u,ck<=guest_entry_grade input mem k/\
evaluate(loopLang.Call None(Some first_name) []None,set_clock(k+ck) (metered_initial input mem base target_mem))=(r,u) /\
Yaks r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Yhuy input mem out events cap source_mem priced src)as(r&u&E&O&obs).
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YDC input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YID s)=(r,YID u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YID s)t Yako LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel Yako(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YDC input mem)))) (fromAList Ylmv)).
rewrite Yakm,simplified_billed;exact Ylmx.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,Yakp in run.
exists ck,(nc_res r),final;split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m,set_clock(clock(set_clock j z)+m)(set_clock j z)=set_clock(j+m)z)by reflexivity.
unfold t in run;rewrite reset in run. exact run. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.

Import Qa4o QdsE QdsS.
End QdsT.

Module QdsU.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QRf QdL9 QdLA QdLF.
Import QxB QdLB IRBackCapDecoderItems QdLD QdLG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdLK.
 
Local Opaque item_cost.
Lemma scalar_item_decl:YlI(strlit "hdr_uint_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]).
Proof. look_up. Qed.
Theorem scalar_item_ok F:@spec_ok F(strlit "hdr_uint_field") (scalar_field(item_cost+3000)2500).
Proof.
apply(body_ok F item_specs 60 _ _ _ _ _(item_specs_ok F)scalar_item_decl eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[a]|?|? ?] [|[[i]|?|? ?] [|[[c]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold guestFn_hdr_uint_field,item_specs;cbn[Yh body].
iwalk;kinds;unfold after in*;first[apply Hx;lia|apply Hr;[lia|split;assumption]].
Qed.
Definition scalar_specs:specs:=[(strlit "hdr_uint_field",scalar_field(item_cost+3000)2500);(strlit "u256_from_be",priced YY6(fun _ _=>True))].
Lemma scalar_specs_ok F:@specs_ok F scalar_specs.
Proof. apply specs_cons;[apply scalar_item_ok|apply specs_cons;[apply YkS2|apply specs_nil]]. Qed.
Theorem wide_work F:@Ycm F YI(Yh guestFn_hdr_u256_field)field_cost.
Proof.
refine(Ytw F scalar_specs 60 _(List.map strlit["arr";"i";"maxb"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|c0[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?];destruct c0 as[[c]|?|? ?].
all:unfold guestFn_hdr_u256_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field,priced].
all:try match goal with H:(if word_cmp Lower(n2w 32) ?n then _ else _)=n2w 0|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;change(w2n(n2w 32:word 64))with 32 in H end.
all:cbn[YY6]in*;unfold after,field_cost in*;apply Hx;lia.
Qed.
Theorem word_work F:@Ycm F YI(Yh guestFn_hdr_word_field)field_cost.
Proof.
refine(Ytw F scalar_specs 60 _(List.map strlit["arr";"i"])_(scalar_specs_ok F)_).
intros vs w L;destruct vs as[|a0[|i0[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=field_cost).
assert(Hx:forall k,k<=field_cost ->kx k)by(intros z H;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=field_cost)with(fun(_:env) (_:world)=>kx).
change(fun(_:panSem.v 64) (_:world) (k:N)=>k<=field_cost)with(fun(_:panSem.v 64) (_:world)=>kx).
clearbody kx.
destruct a0 as[[a]|?|? ?];destruct i0 as[[i]|?|? ?].
all:unfold guestFn_hdr_word_field,scalar_specs;cbn[Yh body].
all:repeat first[progress iwalk|progress unfold scalar_field];try solve[unfold after,field_cost in*;apply Hx;lia].
all:match goal with H:(if word_cmp Lower(n2w 8) ?n then _ else _)=n2w 0|- _=>apply YAu in H;cbn[word_cmp]in H;rewrite YqR in H;apply N.ltb_ge in H;change(w2n(n2w 8:word 64))with 8 in H;
rewrite<-(n2w_w2n n);set(len8:=w2n n)in*;clearbody len8;rename H into M8 end.
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(up_with l(strlit "j") (strlit "v")len8 60 4000))end;
[exists 0;eexists;split;[lia|split;[reflexivity|unfold after in*;lia]]|].
all:intros l' u b(j&x&Lj& -> &Pay);apply kept_turn;[let z:=fresh in set(z:=pcost _);vm_compute in z;subst z;unfold after,field_cost in*;apply Hx;lia|reduce;split;intro G];
[apply more_up in G;[|unfold wrap;lia|unfold wrap;lia]|];lwalk;try solve[unfold after,field_cost in*;apply Hx;lia].
all:exists(j+1);eexists;split;[lia|split;[rewrite(plus_one j);reflexivity|unfold after in*;lia]].
Qed.
End QdsU.

Module QdsV.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Import QdLO QdLG QdsU.
Lemma Ylnz:YlI(strlit "hdr_word_field") [(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field)One.
Proof. look_up. Qed.
Lemma Ylo0:YlI(strlit "hdr_u256_field") [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field)quad.
Proof. look_up. Qed.
Definition Ylo1:=YkRa(header_table|+ (strlit "hdr_word_field",field_cost) |+ (strlit "hdr_u256_field",field_cost)) (strlit "decode_header").
Lemma Ylo2 F:@Yds F(YaX Ylo1).
Proof.
unfold Ylo1;apply YkRd.
exact(YmM _ _ _ _ _ _(YmM _ _ _ _ _ _(YkTt F)Ylnz(word_work F))Ylo0(wide_work F)).
Qed.
Definition step_price:N:=Eval vm_compute in match YdJ(YaX Ylo1)Yc1j with Some n=>n|None=>0 end.
Print step_price.
Lemma Ylo3 F:@Ycm F YI Yc1j step_price.
Proof. refine(Ye6 _(Ylo2 F)_ _ _);vm_compute;reflexivity. Qed.
Definition parse_grade:N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc2B Yc1j step_price 256+YkTv)).
Lemma parse_work {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qc9.YbL s Yc1g parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply YqP;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(Yzh Yc1i Yc22 en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc1z in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc2C _ _ Inc Stay(Ylo3 F)
en z 0 n out j M(YaS _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc2B;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(YkTw z n(YQ _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaP.Ybk(strlit "n")Yc1i eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
Definition headers_grade:N:=1+(Yc2I Yc2N+Yc2R(strlit "hs")8 Yc2O(Yc2R(strlit "hashes")32 Yc1g parse_grade)).
Theorem headers_work F:@Ycm F YI headers_body headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc2N Yc2P)in E,W.
refine(Yzh Yc2N Yc2P s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc2H F Yc2N(Yc2I Yc2N)eq_refl s r t k M).
- intros u G;destruct(Yc2T _ _ G)as(n& -> &N&Cap).
apply(Yc2S _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc2S _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(parse_work b n Mb Nb Cap).
Qed.

Definition headers_price:=Eval vm_compute in headers_grade.
Example headers_checked:headers_grade=headers_price.
Proof. vm_compute;reflexivity. Qed.
Print headers_price.
End QdsV.

Module QdsW.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdLO QdYH.
Definition Ylo4 f:=if bool_decide(f=strlit "htab_set")then Some YlG9 else
if bool_decide(f=strlit "keccak256")then Some sharp_most else None.
Lemma Ylo5 F:@Yds F Ylo4.
Proof.
intros f ps p sh n D;unfold Ylo4.
destruct(bool_decide _)eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-].
assert(S:YlI(strlit "htab_set") [(strlit "t",One);(strlit "key",One);(strlit "value",One)] (Yh guestFn_htab_set)One)by look_up.
rewrite S in D;injection D as _<- _;exact(YlGA F). }
destruct(bool_decide(f=strlit "keccak256"))eqn:A;[|intros Bad;discriminate Bad].
apply bool_decide_spec in A;subst f;intros[= <-];rewrite YkTs in D;injection D as _<- _;exact(YkTq F).
Qed.
Definition row_price:=Eval vm_compute in match YdJ Ylo4(snd YFV)with Some n=>n|None=>0 end.
Lemma row_work F:@Ycm F YI(snd YFV)row_price.
Proof. refine(Ye6 _(Ylo5 F)_ _ _);vm_compute;reflexivity. Qed.
Definition rows_extra(g:exp 64)(b:prog 64):=
match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc2X
else(YI(While g b)+row_price)*Yjo 16)|_=>None end.
Definition database_quote:=normal_quote_using rows_extra YkTx(Yh guestFn_nodedb_build).
Definition database_price:N:=Eval vm_compute in match database_quote with Some v=>v|None=>0 end.
Example database_checked:database_quote=Some database_price.
Proof. vm_compute;reflexivity. Qed.
Lemma rows_work F:let g:=fst YFV in let b:=snd YFV in
@Ycm F YI(While g b) (YI(While g b)+(YI(While g b)+row_price)*Yjo 16).
Proof.
apply(Ybms _ _(strlit "slice_arr")(strlit "i")16 1 false row_price);
[apply Ybmt|reflexivity|reflexivity|split;reflexivity||discriminate|exact(row_work F)].
Qed.
Lemma database_from F n:database_quote=Some n ->@Ycm F YI(Yh guestFn_nodedb_build)n.
Proof.
intro Q;refine(@YBe F rows_extra YkTx(YkTy F)_ n _ Q).
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra E;apply some_value' in E;subst extra;intros s r t k M E Nt W;pose proof(@Yc2Y F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra E;apply some_value' in E;subst extra;exact(rows_work F).
Qed.
Theorem database_work F:@Ycm F YI(Yh guestFn_nodedb_build)database_price.
Proof. exact(database_from F _ database_checked). Qed.

Print database_price.
End QdsW.

Module QdsX.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt QdLA QdLO QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdMc Qij QeM QeO Qlh Qo8 Qoq QdPD QdPE.


Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdsV.headers_price else if bool_decide(f=strlit "header_hash")then YaX header_table f else if bool_decide(f=strlit "nodedb_build")then Some QdsW.database_price else YkwL f.
Definition fast_phase_prices vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))
then Some(0,[f])else option_map Y10(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamS si ph eb f.
 
Definition fast_attempt_rest:N:=1510889110705567744965936-1275040161062873765617921+QdsV.headers_price-2*QdLO.database_price+2*QdsW.database_price.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yh guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YTy(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamD;
intros t[= <-];unfold open_value,fast_pending,YamS;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:YdJ(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YamI _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F:@Yds F fast_static.
Proof.
intros f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdsV.headers_work F)as H;rewrite QdsV.headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "header_hash")).
- exact(YkTt F _ _ _ _ _ D).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(QdsW.database_work F). }
exact(YkwS F _ _ _ _ _ D).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:
Yb2 root start YJM vh ->
Yb2 root start(Yh guestFn_state_init)si ->
Yb2 root start(Yh guestFn_payload_header)ph ->
Yb2 root start(Yh guestFn_execute_block)eb ->
Yb2 root start(Yh guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YNN root start _(fast_phase_prices vh si ph eb)_ _ _(YSR _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Yfi;exact(fast_static_sound _ _ _ _ _ _ D Price).
Qed.
Theorem Ylo6 vh:YjF YJM vh ->phase_ok Attempt(fast_attempt_rest+vh).
Proof. intro V;refine(YbZ _ _ _(YaA _ _ Yhr V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(fast_reached_attempt _ _ vh a b c Vh A B C). Qed.
End QdsX.

Module QdsY.
Import QagW.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import QdMp Qeg QdMq QbW Qjd QaP QdY Qds Qat QaE.
Local Abbreviation row:=Qag8.bloom_log_row.
Local Abbreviation rows:=Qag8.bloom_rows.

Import QdMr QGz Qc9 QmH QxA QKP QdLA QdLP QhI QdRU QdRa QdMs.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:
YRm s hp out st pad front ->Ya s(strlit "logs")logs ->Yl0p s logs(Yr6 front out) ->
Ynd s logs<=31457280 ->
Qc9.YbL s(Yh guestFn_logs_bloom)41000000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=41000000000000000000000-2000000).
assert(Q:Qc9.YbL s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzh;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Yl0p u logs(Yr6 front out)).
{ refine(Yl0q s u _ _ Data _);intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:Ynd u logs<=31457280).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ynd,Qbz.Yaa in Count|-*;rewrite Q;exact Count. }
apply YVP;intros n Nv p Pv i[= <-].
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd u _ _(n2w 8)Lu)(Qbz.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8p.loaded_word _ _ _ _ _(Ybd d _ _(n2w 0)Ld)(Qbz.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoE u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoE u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(Ynd u logs)(Ynd u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb4 u st pad front)by(unfold Yb4;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynd;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzh rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QdsY.

Module QdsZ.
Import Qb8t Q4b QHB Q2o Qac QCn.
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
Import QbA QcM QHB QbR QeG Qar QA0 QT Qah QcN QbG Qbo9 QQ Qc8d Qaf QJ QBh Qjz QG Qc4k Qaz Qvo QvW QtW QsX QaD0 Qee Q20 Q6f Qc8M Qpf Qpv QrJ Qad Q2i Qa5 Q4b QchC QchD QaA Qae Qx5 Qc3r QxF QRV Q3c Q2r Q2Y Qv3 QlG QmL QUz QT8 QXi Q9X QK1 Qvw QMF Qbd QOA Qbb QAB QV4 QN QR8 QboA QaQ Qcj Qb9 Qc8e QXz QEJ QzK Qy6 Qy4 Q9V Qd7 QeH QaR Qas Qdf QFm Qt2 QcoW Qcoc QcoP Qcod Qcoo Qcok QtL Qcom QQ3 Qcoq Q1j QdDF QdDG QdDH QdDR QdD9 QOP QMj Qsl QfT Qkj QAJ QDJ Qdr QBg QDA Qw7 QY QZ Qaq.
Import HostMemory.
Import QQU QQR QYS QPE Qpv Qxs Qpq QOS QCX QrJ QBv QW6 QVZ QBh QFm Qx5 QO3 Qbz QWq QYH QYI QzK QEJ QMj QXX QpL QM3 Qw7 QsF Qd5 Qfy QDJ Qs9 QzO QuM QAb QBE Qy6 QsX.



Import QOn QVK QWZ Qjz Qty QeH.


Import QH7 QWT QXK QWe QWA QZf QVM QS3 QTg QWy QUn QVU QaA QT4 QHB QXW QA0 QbG QI1 QxP QCn Qy4 Qa8 QmF QGv QYu QHo Qvo QvW QtW QxF Qd0 QSA QMg QM9 QVV QZO Qfn QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 Q13 Q6f.


Import QAJ Q8a.

Import QOA Qdr.

Import Q9j Q9i QR8.

Import QAB QvL QIP QaR Q9k Q43 Q3m Qir Q9p Q2i Qcga Qcgc QVY QMh Q9X QK1 Qkj QcnU Qb8t Qcnf Qcna QchE QchD QTu QYJ QOK Qc8t Qcaj QfH Q4b.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ Q0A Q07 Q1D Q2s QGu QOv QNV QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH.
Import Qbf Qaz.

Import Qby Qa1 QaT Qaj Qau QaB.


Import Qca QgB.


Import QcB.


Import QKd QeE QGN.



Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE QaO QuB QT Qah QU Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay QDi Qas Qaq Qdc QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA Qcl Qbs Qjb Qae Qm1 Qwh Qqe QaS Qcs QCh Qvb Q1o Q1E QlK Qbk Q0B Qez QPi QYj Q0C QeP QjI Qbj Qdv QXG QfT QlG Qoi QdV Qe9 Qh5 Qee Q1H Qgm QP2 QQV Q1i QX8 Q34 QtY Q4d Qje QwD QcM Qnl QkX Qem Qa5 Qic.

Import QNO QSq Qc2i Qc2W Qou Qf3 QagD Qc2X Qd7 Qbt Qcc QoG Qol QV5 QmQ.

Import Qcnc QcoS QcoQ QcoR.

Import QcoV QcoX QcoZ Qcoa QcoY QcoU QUB QOY QFY QU9 Qcob Q20 QchI Qcng QchG QT8 QUz Qvw QchP QBf Qpf QaI QMF Q2G QXz Qcod Qcof Qcoe Qcoh Qcoj Q3A Q3d QcTk QeW QQh QrN Qg6 Qb8s Qcok QcoP Qcoc QcoW Qt2 Qcms QSG QCv Qre Qsl QRV Q3c Qrx Q9V QOw Q2o Qb1 QNG Q2r Qcdx QXi Qv3 Qc8e Q2Y Qq8 Q84 QfJ Qb9 Qcj QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import QcM Qol Qbd QcF QY QT Qah QU QoG Qax Qan QZ Qdy Q6X QNh Qa1 Qd5 QQ Qbb Qai Qaf QJ QaV Qac QeW Qn6 Qaa Qbj QaR Qaq QCE Qas QG Qm1 Qc24 QaD0 QbO Qad Qa5 Qbt Qcj QcL.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCh QcYw QYt QbA Qab QdV QbR.
Local Opaque evaluate guestAst.
Import QCh QeW QeG QAy QQ Qae Qt2 Q2j QcoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes.
Local Opaque evaluate Yi guestAst.
Import QcqN Qn6 QAV Qb9 Qas Qcj Qd5.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QaN QcmJ QcmH QcL Qol QfJ QeI QdF QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF Qee QgD Qae Qnx QiD Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2.
Import Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Qcpp QcqP Q7Z Qa0 QOT Qcb QaV QcmP QaN Qka.

Import Q7Z QcqQ QcqV QbA4 QrX QaH QKD Qf0 Qdx Qac QcuH QcuI QcuJ Qau QcuK QgE Qn6 Ql7 QvC Qy2 Qzi QuF QTV QcJ QaA QmF Qbz Qbb QN Qfn Qcl QcuM Qbs QeG QbG QsF Qd5 Q6K QKr QuM Qc4r QLd QZg QcuQ QL4 QcuR QcuS QcuT Qcut QxF QtW Qb30 QiC Qyk QaR QmQ Qad Qbj Qkp Q77 QaI Qas Qb31 QbR QeH Qty Qhv QiI QBf Qjz Qpv QrJ QKw QRH QcrX QcpO Q8w Qcqq Qee QaW QaQ QvW Qcb Qan Qcqm Qcqp Qko Qbi Qa7 Q1k QcmY QSj Qcc Qic QaM Qcmq Qch9 QK1 QcmZ Qcmp Q2o QlG Qcmr Qoi QmL Qbh Qam Qab QIr QTu QvL QIP QZ QfP QTt Qcms QfJ Qag QQ QT5 QTO QSu QaV QpN QgZ Qv3 QcnR QcnS QSP Qt2 Qdr Qsl QYJ QcnP QOP QMj QfT Qkj QAJ QDJ QBg QDA Qw7 QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcM Qpf QbV QbR QeG Qar QA0 QhV QT QU QrJ QbG QsF Qan QI1 Qg6 QfH QxP QCn Qy4 Qd5 Qa8 QmF QcB Qai Qpv QJ Qcd Qac Qq8 Qfy Qs9 QQU QPE QzO QGv QQR QuM QM3 QAb QAB QBE QHo QpL QMg Qjz QN Qas QG Qaz Qvo Qx5 QzK Qy6 QvW QtW QxF QsX Qco QbO QEJ Qad Qee Qd0 QFm QOG QJb QJU QaT Qax QCM QaY Qb5h.
Import extra.
Import QYS Qxs QnJ Qww Qj5 QdV Qpq QOS QCX QBv QW6 QVZ QBh QO3 Qbz QSA QWq QYH QYI Qa5 Qcj QMF QVV QXX Qir QWy QBU Qdf Qb9 Qkp QOn Qrx QVK QWZ Qd7 Qty QeH Qem QcL QmQ QEv QbA QwD Qe9 Qhv QkI QFY QH7 QWT QXK QWe QWA QUB QZf QVM QS3 Qfn QTg QUn QVU QT4 QHB QXW QYu QM9 Qbd Qbt QaQ QaI QYv QYw QWK QYX QXt QZI QXN QZ2 QZ7 QXO Q08 QZO Qbj Q13 Q8n QdE QW7 QUk Qvs Qkx QfJ Qs9 QyG Qay7 Qn1 Qah Qbl QbH Qaf Qaa QaR QPR QRV Q6K Qch6 QiD Qkj QIr Qsl Qt2 Q20 QdF Qg6 QeI QcpI Qac QL4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QPR QKr QcrX QcpO QW7 QIr Qad Qcu3 Q8w QEb Qan Qcb Qcqm Qcqp.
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
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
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
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u.
Open Scope N_scope.
Import Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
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
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq QCj Qcrf QFM QZg QvC Qcrh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM QcuG Qcuu Qcut QcuS QcuT QcuE Q7u QcuP QcuD Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU QbO Qkj.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Import QCj QuF Qzi QvC Qy2 Qcuy QcuL QeW QcM Qdr QOw Qca QMY QoG.
Open Scope N_scope.
Import Qug Qfr QeR Qes Qcuz QcvD QWh Qkx QtL QQ3 Q1j Qcq QNh Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcvE QCj QuF QYT Qcuz QcpG QUC Qkx QQo QUA QM0 QceA Qdq Qlr QTM Qpp QND QeG Qcf QLW QcHF Qc5U Qug Qvs QtL Qdw Qev QaT Qcc Qab QQ.
Import QbO Qco Qjw QEt QhV Q0u QUc Qeu Q0g QBU QzS QLL Qu3 QZC Q0v QS1 Q0w QN1 Qhv QWw Q0z QdT QAz QfZ QcF Qwm QoK QRp Qb2 QiM Qeb QJc Qsm Qno QXT QnR QUr QX5 QiL Qcw Qf7 Qgg QW1 QYp QX6 Qxb QLb Q0h Qvp Qag QTs QI5 QZY QWG Qkp QC9 QUi QVl Qgo QfD Qg5 QgX QaN Qeq QcG Qe0 Qfh QcU Qdu Qbv QdN Qdx QcY ProtectedGlobal Qf2 QbE QbH QfC Qak QbC Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qao QbN QcT Qey Qd2 Qdp Qc6 QeK QcC Qek Qaw Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn Qcq Qav QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qhk Qgt QhW Qb5 QhO Qhc QhS Qg9 QhU QhX QhM Qfr QhK Qfx Qfe QeR Qes Qf3 Qdz QfL QhZ Qkc QfQ Qcv Qdy Qj0 QkZ Qbc QgG QkI QnQ QOY Q0A Q07 Q1D Q2s QGu Qpf QOv QNV QnJ QmL QLx QEv QyQ Qtc Qj5 QbR Qf0 Q2h QaD QcD QaP QbJ QaG QgT Qfl Qdd QaK Qbi Qlf QgV QgS QfW QlC Qml Qmm Qi9 QfK QcN Qdj QdM QlE Qih Qjn Qgf QiO QhN QfB Qmj Qib Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn QA2 Qlb Qzz QsC Qww Q2w QiH QQh.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.

Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN QPi QYj Q0C QeP QjI Qbj Qdv QXG Qvw Qcj QfT QmQ QlG Qoi QdV Qe9 Qh5 Qd7 Qb9 Qee Q1H Qgm QP2 QQV Q1i QU9 Qg6 QOY QQh QFY QX8 Q3d Q3A Q34 QCv QtY Q4d Qrx Qje QwD QeW QcM Qnl QkX Qem Qa5 Qre Qic QSG Qcox Qcoy QaC Qcr QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax Qv9 QiK Qcot Qcou QH8.

Import QQ3 QdE Qcc QNB QmP QjY Qc1 QEV Qwt QuB QIM Qrm QuX QtL Q2j Qcoq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QbR Qje QdV Qd7 Qmt Qre Qic Qcr QNB QF7 QmP QJ Qad QZ Qau QaM Qai Qac Qek QaK Qan QQ QG QN QT Qaf Qab Qcz Qae Qav Qdv Qah Qby Qd6 QaS Qq4 QkZ QMB Qaz Qj5 QbN Qcs QfO Qft Qrx QuF Qcq Qc6 QfP QcW Qxr QeE QeG QiC Qb5 Qfr Q4z QL2 QL1 QqU.
Open Scope N_scope.
Import Qaq Qak QY Qcc QNO QSq Q0i QcS QLm QiK Qv9 Qko QAv Q1z Qq4 QkZ Qou Q1y QbA Qa5 Qas QkX Qnl Qbs QIk QaQ Qbb Qbd Qem QbR Q1I Qbt Qcj Qb9 Qd7 QyI QFz QFW Q2K QgE Qlz Qf0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QXL QVc QQf Qtv Qf0 QQD Qsx QUp QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx QZp Q1C QFW QKD QaO QXr QXe QVf Q1Y Qka.
Import QM2 QW3 QZS QDu QZo Qko Qbr ProtectedGlobal Qa3 Qbv Q1m Q1Q Qbh Qcc.
Import QW5 QNL.
Import HostMemory.
Import QYP Qah Q1Z Q0V Q2Z Qaq Qas QeW QcL QyI QEf Q2J QnQ QqK QoG QDu Q1f QkI.
Import QaA QYh Qb6 QVS Qar QFr QEP QaC QQq QeI QLX Q2T Q3u QWs QwQ QiD QiX Q0j QaI QTr QmE QaW Qcp Qag Q4q Q3K QMd QJ5 QbJ QaB QgZ QbT Qu1 Q4E QMq Qfd Qbo Qbp Qxe Q06 QRD QYi Qme Qd5 Qc5 QOh Qgr Qnx QaR Qqd QKw QMp Q4F Q4e Qiz QQn Q4G Q3n Qa7 Q4r Q4H ReceiptHistoryRelocationStep Q2B ReceiptHistoryCoveredDestroy Qa8 QTn QD6 QVm Qjl Qbj QwZ QGU Qa9 Qwy QkP QdC QbG QaJ Qcu QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 QhQ Qd0 Qct Qhh Qfn Qb2 QdA Qgd QCo Q12 QiI QYR QB9 QgG QSg QdI QXM Q3J QvV Q3U Q3x QXE Q1s Q35 Q3V Q36 QTV Q44 Qy2 QvC Qzi Q0O QRE Qqe.
Import alignment.
Import panLang.
Import QOV.

Open Scope N_scope.
Import Q4Q Q4Y Q4M Q4C Q2C QB4 Q4p QBL QR0 QZG Q4N Q0J Q4k QT6 QzU Q4D Q1J QdP Qbw Qbq QaU Qbg Qbu QLd Q3b QFJ.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Q5i Q5y QNH Q3i Qzk QpN QEb QdN Qbk Qs5 QCG Qvt.
Import panLang.
Import Q5K Q4X.
Import panLang.
Import Qwh Qcf Q3z QcM QSY QQS QLh QQg Q3I QCR QNS QbI QTT QMD Qv7 QOD QSl QWJ QR7 QCy Qjf QdD Qni Qqy QLM Qn7 Q1M QTm Qjd QRk Qmb QSz QPQ QQs QGP QXs QIq QE5 QsI QFP QzT Q3W QYx QIR Q3B QYy QTo QSb QZV Q6S Qcl QFM Qug QIW QND Q5a Qfe Qfx Qca Qlr Qbs Qdw QYT Qvb QtY QjY QdS Qc1 QuB QmK QuX QxN QMx QIb.
Import alist.
Import Qea Qay Qdb Qdq Qev Qm1 Qn4 QM0 QRd QLW Qpp.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcuu QcuQ QuF Qzi QeG Qf0 QlU QcuG QcuD QcvH QCj QL4 Qkx Qvs QUC QKr QdD.

Import QcvM QcuS QcvJ QcvI QcvG QcvF QcvE Q7u QcuP Qcux Qcuz QvC Qy2 Qcuy Qcom QcuC.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdDT QdDP QdHD QdHL QcvN QdHC.

Import Qcus Qcux Qy2 Qje Qrx QSb QZV QOw Qzi Qcr3 QcvF QdDH QdDQ QdDU QdDV QdDW Qq2 Qc2U QahY Qm1 QpH QpM Qh8 Qcoq.


Import QN QT QJ Qaf QaN Qeq Qah Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qay QQ Qaa QbC Qdb Qf1 Qdi QeB Qbx Qa7 Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QU Qaw Qak QZ Qdm Qc8 QcE Qfz QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qge QaY Q7I Qgt QeD Qdw Qev Qac Qdq QaYE Qq4 QPl Qc1 QaM Qai QaV QaYK QaNR QaYb QmK.

Import QaYd Qrm Qav Qc2N.

Import Qc2h.

Import Qc2j QaZH Qc2f Qc2b QaZJ Qhc QaXx Qad Qbf Qd6 Qc2g Qc2e.

Import Qaaf QcK QaD Q0c Qc2R Qou QH8 Qc2O Qc2T Qc2S Qc2X Qc2l Qan QY QfM QiY QcG QuX Qc2k Qcr.

Import Qlr Qds Qfd Qasa QaB QNO Q9g QnS QaC QNh Qv9 Qc2s Qc2i Qc2W Qkx QcuC Q1j Qcos QQ3 Qcor QdD QCA QdH5 QdH4 QWh Qfs Qgx Qbk QaT QdH6 QdH7 QdIe Qcok QCv Qre Qb5 QqF Qjb QuY Qcol.

Import Qdf Qgd QfJ QbV QeG QBS Qc2r Qc2V Qc2m QaYW Qc2n Qcc QcH8 Qay7 QNQ QdE Qa1 QcB Qcon QX8 Qwh QeW QcTD QmL QlG QcSZ QjY Qcj Qct QSG QtL Qt2 Q2j Qc2q QcTf Qdr Qsl QcTv QcTw QcTp Qcop.

Import QdDS Qcoo QcoP QdRK QdRL QdRM QdRN QdRO QdRP QdRQ.
Local Opaque evaluate Yi guestAst.

Import QaZ8 Qaw Q9Y QdHC QdHD Qa2 Qafn Qb0 Qrm.

Import Qafx QPT QaO4 QafG QIL Qbk QaT QjS QvQ QsH QeA QdHU Qcn QaS.

Import QdRR QdRS QQO QanN QjD QbU QOG Qax QcU Qeq QcY Qdx QcG.


Import QarF QPW.












Import Qaf Qcm QbH QbC QkB QEX QgC Qw6 Qa4 QaF Qcx Qix Qap QbB Qce QaY Qpj QlB QcIA Qcy.




Import QZL QXw QsB Qaei Qaer Qao QU Qac Qaem Qaeu Qaev QBy Qaex Qaez.


Import Qaeq QafH QafL.


Import QahR Qq3 QGh QiW QnV QBK QaJS.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5.

Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk QafG QmB Qaee Qaef Qaey QwL QeM QeO QJm Qfm QiJ Qlh Qyv QaM QvD Qaa Qa2 QahP Qag9 QagA QdRT Qcq4 Qcpt Qcps Qcb QdMp QdRU QdRb QdRg QdRh QaE Qat.

Local Opaque evaluate Yi guestAst source_work.
 
Import QdsY.
Definition bloom_price:N:=41000000000000000000000.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YDv(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YDv p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
 
Definition at_call(s:S)(p:prog 64)(u:S):=(p=YyY/\u=s) \/
exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI YyY+bloom_price.
Lemma call_quote:QbS.normal_quote_using(fun _ _=>None)bloom_only YyY=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->
Qc9.YbL(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qc9.YbL s YyY bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN5(at_call s)YDv _(fun _ _=>None)bloom_only _ YyY bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold YyY,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps YyY sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YDv p))(Qci.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Yl0V t raw safe ->Yl0p t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:
mapped start ->base_addr start=n2w 2701131776 ->
reached QG.entry_call start YA0 e ->reached QG.entry_call start YyY s ->
Yo e he ->w2n he<=w2n Yz ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->Yl0T e bo raw data m cap ->
lreach YA0 e YyY s ->Qc9.YbL s YyY bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdUe start s YyY M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qel.YmY _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(Qel.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(Qel.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qci.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yab he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h&_&X&_);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs&Vals&Look&_).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as<-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qc9.YbL ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yab he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yab he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YRm entry(Yab he(n2w 256))he Yc8 Yc7 YG).
{ unfold YRm;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl0W e entry bo raw data m cap he He Rows
(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yz)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.

Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YjG d s0 k ->Yl0X(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->YjF YyY bloom_call_price.
Proof.
intros Two Exits;refine(YkhR d _ _ _).
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _ YkOC(YaA _ _ YfK Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZs input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl0o start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhS d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Yl0k input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl15 input ctxt s0 k 1 D U1 P1)Sites Writers Inputs
(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl18 start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Rows Rest r t j E Ok W).
Qed.
End QdsZ.

Module Qdsa.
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

Import Qt3.
Definition chunks(x:N):=(heapEnd-x+63)/64.
Lemma Ylo7 x:x<heapEnd ->chunks(x+64)<chunks x.
Proof.
intros L;unfold chunks;pose proof(N.div_mod(heapEnd-x+63)64 ltac:(lia));pose proof(N.mod_lt(heapEnd-x+63)64 ltac:(lia)).
pose proof(N.div_mod(heapEnd-(x+64)+63)64 ltac:(lia));lia.
Qed.
Definition Ylo8 {F} (s:state 64 F) :=
match eval s YFh with Some(Val(Word w))=>chunks(w2n w) |_=>0 end.
Local Opaque Yi evaluate.
Lemma Ylo9 {F} (s t:state 64 F) :mapped s ->evaluate(YVf,s)=(None,t) ->
Ylo8 t<Ylo8 s.
Proof.
intros M E;pose proof E as Run;unfold YVf in E;destruct(Ya4 _ _ _ _ E)as(u&C&S).
destruct(YxT _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YFh)as[actual|]eqn:ptr;try discriminate args.
cbn[YFh local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(Ya5w s "p" base idx B I)as A.
pose proof(YaD2 s u _ YFh _ M A C)as Valid.
pose proof(YoX(strlit "p")YVf 0 eq_refl s base B)as K.
pose proof(YoX(strlit "i")YVf 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold Ylo8,YFh;rewrite A,(Ya5w _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YIa in Valid;unfold word_add at 1;rewrite w2n_n2w;
change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small;
[apply Ylo7;lia|change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdsa.

Module Qdsb.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import Qdsa QEA QnN QdLF Qa0 QFQ.
 
Definition sha_loop_guard:exp 64:=match Y35 with Seq _(Dec _ _ _(Seq(While g _)_))=>g|_=>Const(n2w 0)end.
Lemma sha_shape:Y35=Seq(match Y35 with Seq a _=>a|_=>panLang.Skip end) (Dec(strlit "i")One(Const(n2w 0)) (Seq(While sha_loop_guard YVf) (match Y35 with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end))).
Proof. reflexivity. Qed.
Definition sha_loop_work:N:=4290000000000.
Lemma YloA F:@Ycm F YI YVf 8100.
Proof.
intros s r t k M E G W;refine(N.le_trans _ _ _(Ye6 _(YkVH F)YVf 8078 _ s r t k M E G W)_);vm_compute;first[reflexivity|discriminate].
Qed.
Lemma sha_loop_fine F:@Ycm F YI(While sha_loop_guard YVf)sha_loop_work.
Proof.
intros s r t k M E Ok W.
set(inv:=fun(st:state 64 F)n=>mapped st/\ n=1+Ylo8 st).
eapply N.le_trans.
- eapply(Ynt YI sha_loop_guard YVf inv 8100);[|exact(conj M eq_refl)|exact E|exact Ok|exact W].
intros st n v ret u[T ->]guard nz pos Run Good;split.
+intros j;exact(YloA F(dec_clock st)ret u j T Run Good).
+destruct ret as[ex|];[destruct ex|];try lia.
*exfalso;exact(Ya3x YVf eq_refl _ _ Run).
*exists(1+Ylo8 u);split;[|split;[exact(YQ _ _ _ _ Run T)|reflexivity]].
apply N.add_lt_mono_l;exact(Ylo9(dec_clock st)u T Run).
- assert(Cap:Ylo8 s<=chunks 0)by(unfold Ylo8;destruct(eval s YFh)as[[[w]| | ]|];try lia;unfold chunks;apply N.Div0.div_le_mono;lia).
apply N.le_trans with(m:=YI(While sha_loop_guard YVf)+(YI(While sha_loop_guard YVf)+8100)*(1+chunks 0));[apply N.add_le_mono_l,N.mul_le_mono_l;lia|vm_compute;discriminate].
Qed.
Definition sha_env(f:mlstring):=if bool_decide(f=strlit "sha256_finish")then Some 417 else YkVE f.
Lemma sha_env_sound F:@Yds F sha_env.
Proof.
intros f args p sh n D;unfold sha_env;destruct(bool_decide _)eqn:B;[|exact(YkVH F f args p sh n D)].
apply bool_decide_spec in B;subst f;intros[= <-];exact(QdLF.sha_env_sound F _ _ _ _ _ D eq_refl).
Qed.
Definition sha_quote:=normal_quote_using(fun _ _=>Some sha_loop_work)sha_env Y35.
Definition sha_price:N:=Eval vm_compute in match sha_quote with Some k=>k|None=>0 end.
Print sha_price.
Example sha_quote_checked:sha_quote=Some sha_price.
Proof. vm_compute;reflexivity. Qed.
Lemma some_value(a b:N):Some a=Some b ->a=b.
Proof. intro E;injection E as E;exact E. Qed.
Theorem sha_work F:@Ycm F YI Y35 sha_price.
Proof.
refine(@YBe F(fun _ _=>Some sha_loop_work)sha_env(sha_env_sound F)Y35 sha_price _ sha_quote_checked).
rewrite sha_shape;cbn[loop_obligations].
split;[vm_compute;repeat split|split;[|vm_compute;repeat split]].
intros extra H;apply some_value in H;subst extra;intros s r t k M E Nt W;pose proof(sha_loop_fine F s r t k M E Nt W);lia.
Qed.
Local Transparent Yi guestAst.
Lemma sha_decl:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Y35,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition requests_table:specs:=[(strlit "heap_mark",Ygo 2);(strlit "heap_release",Ygo 5);(strlit "alloc",Ygo 84);(strlit "sha256",Ygo sha_price)].
Lemma requests_table_ok F:@specs_ok F requests_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkPp);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[exact(Yy1 F _ _ _ _ _ sha_decl(sha_work F))|apply specs_nil].
Qed.
Local Opaque sha_price.
Definition slice_step:N:=sha_price+100.
Definition requests_hash_price:N:=slice_step*1944059872+sha_price+1000.
Definition slice_state a n(o:panSem.v 64)c m a0(l:env) (_:world) (k:N):Prop:=exists i,inside a(16*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "cat",ValWord c);(strlit "mark",ValWord m);(strlit "arr",ValWord a);(strlit "n",n);(strlit "out",o)] /\k<=a0+slice_step*i.
Lemma next_slice p i:inside p(16*i) ->ordinaryDomain(p+n2w i*n2w 16)%w ->ordinaryDomain(p+(n2w i*n2w 16+n2w 8))%w ->inside p(16*(i+1)).
Proof.
intros In A B;rewrite word_mul_n2w in*;pose proof(Y7k _ _ In)as Top;unfold Yi7 in Top.
assert(V:w2n(n2w(i*16):word 64)=16*i)by(rewrite small_word;unfold wrap;lia).
destruct(YkPP p(n2w(i*16))8 16 ltac:(rewrite V;exact In)eq_refl eq_refl A B)as[Next _].
rewrite V in Next;replace(16*(i+1))with(16*i+16)by lia;exact Next.
Qed.
Theorem requests_hash_work F:@Ycm F YI(Yh guestFn_compute_requests_hash)requests_hash_price.
Proof.
refine(Ytw F requests_table 30 _[strlit "arr";strlit "n";strlit "out"]_(requests_table_ok F)_).
intros vs w L;destruct vs as[|arr[|n[|o[|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=requests_hash_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=requests_hash_price).
assert(Hx:forall k,k<=requests_hash_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=requests_hash_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=requests_hash_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_compute_requests_hash,requests_table;open_step;gwalk;try(apply Hx;unfold after,requests_hash_price in*;lia).
destruct arr as[[arr]|?|? ?].
all:match goal with
| |- goes _ _(While _ _) [_;(_,panSem.Val(Word ?c));(_,panSem.Val(Word ?m));(_,panSem.Val(Word ?z));(_,?y);_]_ ?b _ _ _ _=>apply(Yfk(slice_state z y o c m b))
| |- goes _ _(While _ _) [_;(_,?c);(_,?m);(_,?z);(_,?y);_]_ ?b _ _ _ _=>
apply(Yfk(fun l' _ a'=>(exists i:word 64,l'=[(strlit "i",panSem.Val(Word i));(strlit "cat",c);(strlit "mark",m);(strlit "arr",z);(strlit "n",y);(strlit "out",o)]) /\a'=b))end.
{ exists 0;split;[left;reflexivity|split;[reflexivity|lia]]. }
{ intros l u a(i&In& -> &Pay);pose proof(Y7k _ _ In)as Top;unfold Yi7 in Top.
assert(Rest:a+slice_step<=requests_hash_price-900)by(unfold requests_hash_price,slice_step in*;unfold after in*;nia).
reduce;split;[apply Hx;unfold after,slice_step in*;lia|split;intro G].
- gwalk;try(apply Hx;unfold after,slice_step in*;lia).
match goal with A:ordinaryDomain(arr+n2w i*n2w 16)%w,B:ordinaryDomain(arr+(n2w i*n2w 16+n2w 8))%w|- _=>pose proof(next_slice arr i In A B)as In' end.
exists(i+1);split;[exact In'|split;[rewrite word_add_n2w;reflexivity|unfold after,slice_step in*;lia]].
- gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,slice_step in*;lia. }
all:try(split;[eexists;reflexivity|reflexivity]).
all:intros zz uz az[[iz ->] ->];reduce;split;[apply Hx;unfold after,requests_hash_price in*;lia|split;intro G];gwalk;first[apply Hx|apply Hr;[|exact I]];unfold after,requests_hash_price in*;lia.
Qed.
End Qdsb.

Module Qdsc.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj QdNw Qvx QG QaT Qafn QdRK QdRS QdRT QdsZ.
 
Definition bloom_marks(p:prog 64):option N:=if YDv p then Some bloom_call_price else None.
Section Marked.
Variable marks:prog 64->option N.
Variable symbolic:exp 64->prog 64->option Y9W.
Fixpoint marked_open(env:mlstring->option Y9W)(p:prog 64):option Y9W:=
match marks p with Some n=>Some(Y10 n)|None=>
YamC(YI p)(match p with
|Dec _ _ _ q=>marked_open env q
|Seq a b=>YamB(marked_open env a)(marked_open env b)
|If _ a b=>YamA Yam9(marked_open env a)(marked_open env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>YamB(env f)(marked_open env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(Y10 0)end)end.
Theorem marked_correct loops prices env callee:(forall g b,YTy prices(symbolic g b)(loops g b)) ->(forall f,YTy prices(env f)(callee f)) ->
forall p,YTy prices(marked_open env p)(region_quote marks loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;cbn[marked_open region_quote];(destruct(marks _)as[n|];[exact(YamD prices(Some n))|]);
apply YamE;try solve[exact(YamD prices(Some 0))|apply Loops|apply IH|apply YamG;apply IH|apply YamH;apply IH|apply YamG;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply YamG;[apply Calls|apply IH].
Qed.
End Marked.

Definition block_known(f:mlstring):=if bool_decide(f=strlit "compute_requests_hash")then Some Qdsb.requests_hash_price else QdNw.block_known f.
Lemma block_known_sound F:@Yds F block_known.
Proof.
intros f args p sh n D Q;unfold block_known in Q;destruct(bool_decide _)eqn:B;[|exact(QdNw.block_known_sound F _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f;injection Q as<-;rewrite QdLL.requests_decl in D;injection D as _<- _;exact(Qdsb.requests_hash_work F).
Qed.
Definition known_symbol f:=if existsb(fun k=>bool_decide(f=k))YanI then Some(0,[f])else option_map Y10(block_known f).
Definition known_env(cost:mlstring->N)f:=if existsb(fun k=>bool_decide(f=k))YanI then Some(cost f)else block_known f.
Definition log_block_price:N:=Eval vm_compute in match marked_open bloom_marks(fun _ _=>Some(0,[YanJ]))known_symbol YiK with Some(n,_)=>n|None=>0 end.
Print log_block_price.
Lemma log_structure:marked_open bloom_marks(fun _ _=>Some(0,[YanJ]))known_symbol YiK=Some(log_block_price,YanK).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma marked_regions_hold {F}(valid:prog 64->state 64 F->Prop)marks:(forall q n,marks q=Some n ->YDx valid q n) ->forall p,region_checks valid marks p.
Proof.
intro H;fix IH 1;intro p;destruct p;cbn[region_checks];(destruct(marks _)as[n|]eqn:E;[exact(H _ _ E)|]);try exact I;try solve[apply IH|split;apply IH].
destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.
Lemma loops_checks {F}root(start:state 64 F)loop:forall p,reached_loops root start loop p ->context_checks(reached root start)(fun _=>true)loop p.
Proof.
fix IH 1;intros p;destruct p;cbn[reached_loops context_checks];intro H;split;try reflexivity;
try solve[exact H|apply IH,H|destruct H as[L R];split;apply IH;assumption].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH,H.
Qed.
Local Opaque block_known log_block_price bloom_call_price.
Theorem log_calculation cost:region_quote bloom_marks(fun _ _=>Some(cost YanJ))(known_env cost)YiK=Some(open_value cost(log_block_price,YanK)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ log_structure).
- intros;apply named_quote.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply YamD].
Qed.
Theorem log_block_work(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->Yb2 root start YyY bloom_call_price ->
YanT root start cost ->Yb2 root start Yek(4+cost YanJ) ->
Yb2 root start YiK(open_value cost(log_block_price,YanK)).
Proof.
intros root M Bloom Calls Loop.
refine(Y5W bloom_marks(fun _ _=>Some(cost YanJ))(known_env cost)(reached root start)(fun _=>true)_ _ YiK _ _ _(log_calculation cost)).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))YanI)eqn:H.
+intros[= <-];apply existsb_exists in H as(k&Mem&Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+intro Q;apply(Yfi root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(YDv q)eqn:Mk;[injection Q as<-|discriminate Q].
pose proof(Yc5 YDv _ _ _ _(proj1 M)At Mk)as In;change(List.In q(YeZ YDv QG.entry_call))in In;rewrite Yl0l in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks;unfold YiK,Yh;cbn[guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply some_value' in H;subst extra;exact Loop.
Qed.

Import QeM QeO Qij Qo8 Qoq Qwc.
Theorem log_block_phase_late d:2<=d ->covered_exit_facts_late d ->phase_ok Block log_block_price.
Proof.
intros Two Exits;refine(YbZ _ _ _(YaA _ _ Yhr(covered_bloom_call_late d Two Exits))).
intros input ctxt s0 k(D&Bloom);cbv zeta;intros cost Calls Loop.
unfold start_setup in D.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
exact(log_block_work _ cost M Bloom Calls Loop).
Qed.


Theorem log_block_closed:phase_ok Block log_block_price.
Proof. exact(log_block_phase_late 17 ltac:(lia) (QdS5.covered_exit_facts_hold Qfm.Yc3 QiJ.YfK)). Qed.
End Qdsc.

Module Qdsd.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Fixpoint loops(p:prog 64):list(exp 64*prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>loops q|Seq a b|If _ a b=>loops a++loops b|While e q=>(e,q)::loops q|_=>[]end.
Definition tx_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd]in snd(List.nth 0(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).
Definition wd_row:=Eval cbv[loops Yh guestFn_block_rlp_length body Datatypes.app List.nth snd Datatypes.app]in snd(List.nth 1(loops(Yh guestFn_block_rlp_length)) (Const(n2w 0),Skip)).

Definition YloB {F}(s:state 64 F) (e:exp 64):N:=
match eval s e with Some(Val(Word w))=>heapEnd-w2n w|_=>0 end.
Lemma YloC {F}(s t:state 64 F)e w d:
eval s e=Some(ValWord w)->eval t e=Some(ValWord(w+n2w d)%w)->
w2n w<heapEnd->0<d<=64->YloB t e<YloB s e.
Proof.
intros A B H D;unfold YloB;rewrite A,B;cbn[ValWord].
unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616.
assert(heapEnd<1099511627776)by(vm_compute;reflexivity).
rewrite(N.mod_small d)by lia;rewrite N.mod_small by lia;lia.
Qed.
Theorem YloD {F} g b e n:
@Ycm F YI b n->
(forall(s t:state 64 F)r,mapped s->evaluate(b,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YloB t e<YloB s e)->
@Ycm F YI(While g b) (YI(While g b)+(YI(While g b)+n)*(1+heapEnd)).
Proof.
intros Fee Step s r t k M E Nt W.
set(inv:=fun(u:state 64 F)j=>mapped u/\ j=1+YloB u e).
eapply N.le_trans.
- refine(Ynt YI g b inv n _ _ s r t(conj M eq_refl)E Nt k W).
intros u l v o z(Map& ->)G Nz Cl B Good;split.
+exact(fun j=>Fee(dec_clock u)o z j Map B Good).
+assert(Q:o=None \/o=Some panSem.Continue ->exists m,m<1+YloB u e/\ inv z m).
{ intro Active;exists(1+YloB z e);split;[|exact(conj(YQ _ _ _ _ B Map)eq_refl)].
pose proof(Step(dec_clock u)z o Map B Active)as D;unfold YloB,dec_clock in D;rewrite eval_set_clock in D;apply N.add_lt_mono_l;exact D. }
destruct o as[o|];[destruct o;try lia|];apply Q;auto.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold YloB;destruct(eval s e)as[[[w]|fs|nm fs]|];lia.
Qed.
Print tx_row. Print wd_row.
End Qdsd.

Module Qdse.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Definition YloE(fn:decl 64):=snd(List.nth 0(Qdsd.loops(Yh fn)) (Const(n2w 0),Skip)).
Definition YloF:=YloE guestFn_ssz_check_offsets.
Definition split_row:=YloE guestFn_ssz_split_var_list.
Definition YloG:=YloE guestFn_decode_bytes_list.
Definition YloH:=YloE guestFn_decode_requests.
Definition YloI:=YloE guestFn_decode_stateless_input.
Definition reading {F}(p:prog 64)byte a:=forall(s t:state 64 F)r,
evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->exists v,eval s(Ya7I byte a)=Some v.
Lemma YloJ F x sh a es tail:
@reading F(Dec x sh(Op Or(LoadByte a::es))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma YloK F dst a es tail:
@reading F(Seq(Store dst(Op Or(LoadByte a::es)))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s dst)as[[[w]|fs|nm fs]|];try solve[intros E[->| ->];discriminate].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma YloL {F} p base d byte:
@reading F p byte(indexed_address base(strlit "i")d)->
nested_stride base p=Some 0->nested_stride(strlit "i")p=Some 1->0<d<=64->
forall(s t:state 64 F)r,mapped s->evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->
YloB t(indexed_address base(strlit "i")d)<YloB s(indexed_address base(strlit "i")d).
Proof.
intros Read Base Step D s t r M E A.
destruct(Read s t r E A)as(v&V).
destruct(Y7y _ _ s _(proj2 M)V)as(w&W&_&H).
refine(YloC s t _ _ d W _ H D).
destruct(Ya7H _ _ _ _ _ W)as(b&i&B&I&J);injection J as ->.
pose proof(YhS _ _ _ Base s b B)as B'.
pose proof(YhS _ _ _ Step s i I)as I'.
rewrite E in B',I';destruct A as[->| ->];[|contradiction].
rewrite(proj1 WORD_ADD_0)in B';rewrite(Yus _ _ _ _ _ d B' I'),Ya9h,N.mul_1_l;reflexivity.
Qed.
Lemma YloM F:@reading F YloF false(indexed_address(strlit "offs")(strlit "i")8).
Proof. intros s t r;apply Ya9g;reflexivity. Qed.
Lemma YloN F:@reading F split_row true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold split_row,YloE;cbn[Yh body guestFn_ssz_split_var_list loops List.nth snd app];apply YloJ. Qed.
Lemma YloO F:@reading F YloH true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold YloH,YloE;cbn[Yh body guestFn_decode_requests loops List.nth snd app];apply YloK. Qed.
Lemma YloP F:@reading F YloI true(indexed_address(strlit "wp")(strlit "i")4).
Proof. unfold YloI,YloE;cbn[Yh body guestFn_decode_stateless_input loops List.nth snd app];apply YloK. Qed.
End Qdse.

Module Qdsf.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Import Qdse QaP.
Definition YloQ:exp 64:=RField 0(Var Local(strlit "r")).
Definition YloR:exp 64:=Op Add[YloQ;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YloS F x a yes no tail:
@reading F(Seq(If(Cmp Lower x(panLang.Load One a))yes no)tail)false a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp _ _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(panLang.Load One a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval]in V,Z;rewrite Z in V;destruct(eval s x)as[[[w]|fs|nm fs]|];discriminate.
Qed.
Lemma YloT F:@reading F YloG false YloR.
Proof. unfold YloG,YloE;cbn[Yh body guestFn_decode_bytes_list loops List.nth snd app];apply YloS. Qed.
Definition addr e:exp 64:=Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YloU {F} (s t:state 64 F)e w:
eval s(addr e)=Some(ValWord w)->eval t e=eval s e->evaluate(YloG,s)=(None,t)->
eval t(addr e)=Some(ValWord(w+n2w 16)%w).
Proof.
intros A B E;unfold addr in*;cbn[eval extra.OPT_MMAP]in A|-*;rewrite B.
destruct(eval s e)as[[[p]|fs|nm fs]|]eqn:P;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhS(strlit "i")YloG 1 eq_refl s i I)as I'.
rewrite E in I';unfold Ya in I';rewrite I';injection A as<-.
change(Some(ValWord(p+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
Qed.
Import Qds.
Lemma YloV {F}(s t:state 64 F)r:mapped s->evaluate(YloG,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YloB t YloR<YloB s YloR.
Proof.
intros M E Active;destruct(YloT F s t r E Active)as(v&V).
destruct(Y7y _ _ s _(proj2 M)V)as(w&A&_&H).
refine(YloC s t YloR w 16 A _ H ltac:(lia)).
pose proof(YfQ YloG eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
refine(YloU s t YloQ w A _ E).
pose proof(Ybk(strlit "r")YloG eq_refl s t None E I)as R.
unfold YloQ;cbn[eval];rewrite R;reflexivity.
Qed.
End Qdsf.

Module Qdsg.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd Qdse Qdsf QbS QcV Qqt QO9.
Definition cap(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition table0:=Yahu.
Lemma sound0 F:@Yds F(YaX table0).
Proof. exact Yahv. Qed.
Definition amount1:=Eval vm_compute in match normal_quote_using cap(YaX table0) (Yh guestFn_ssz_split_var_list)with Some n=>n|None=>0 end.
Print amount1.
Definition row1:=Eval vm_compute in match YdJ(YaX table0)split_row with Some n=>n|None=>0 end.
Definition table1:=table0|+ (strlit "ssz_split_var_list",amount1).
Lemma sound1 F:@Yds F(YaX table1).
Proof.
refine(YmM _ _ _(Yh guestFn_ssz_split_var_list)_ _(sound0 F)_ _).
- vm_compute;reflexivity.
- refine(YBe cap _(sound0 F)_ _ _ _).
+unfold Yh;cbn[guestFn_ssz_split_var_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YloD _ split_row _ row1 _(YloL _ _ _ _(YloN F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye6 _(sound0 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount2:=Eval vm_compute in match normal_quote_using cap(YaX table1) (Yh guestFn_decode_bytes_list)with Some n=>n|None=>0 end.
Print amount2.
Definition row2:=Eval vm_compute in match YdJ(YaX table1)YloG with Some n=>n|None=>0 end.
Definition table2:=table1|+ (strlit "decode_bytes_list",amount2).
Lemma sound2 F:@Yds F(YaX table2).
Proof.
refine(YmM _ _ _(Yh guestFn_decode_bytes_list)_ _(sound1 F)_ _).
- vm_compute;reflexivity.
- refine(YBe cap _(sound1 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_bytes_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YloD _ YloG _ row2 _ YloV s r t k M E Nt W).
refine(Ye6 _(sound1 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount3:=Eval vm_compute in match normal_quote_using cap(YaX table2) (Yh guestFn_ssz_check_offsets)with Some n=>n|None=>0 end.
Print amount3.
Definition row3:=Eval vm_compute in match YdJ(YaX table2)YloF with Some n=>n|None=>0 end.
Definition table3:=table2|+ (strlit "ssz_check_offsets",amount3).
Lemma sound3 F:@Yds F(YaX table3).
Proof.
refine(YmM _ _ _(Yh guestFn_ssz_check_offsets)_ _(sound2 F)_ _).
- vm_compute;reflexivity.
- refine(YBe cap _(sound2 F)_ _ _ _).
+unfold Yh;cbn[guestFn_ssz_check_offsets body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YloD _ YloF _ row3 _(YloL _ _ _ _(YloM F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye6 _(sound2 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount4:=Eval vm_compute in match normal_quote_using cap(YaX table3) (Yh guestFn_decode_payload)with Some n=>n|None=>0 end.
Print amount4.
Definition table4:=table3|+ (strlit "decode_payload",amount4).
Lemma sound4 F:@Yds F(YaX table4).
Proof.
refine(YmM _ _ _(Yh guestFn_decode_payload)_ _(sound3 F)_ _).
- vm_compute;reflexivity.
- refine(YBe cap _(sound3 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_payload body loop_obligations];repeat split.
+vm_compute;reflexivity.
Qed.
Definition amount5:=Eval vm_compute in match normal_quote_using cap(YaX table4) (Yh guestFn_decode_requests)with Some n=>n|None=>0 end.
Print amount5.
Definition row5:=Eval vm_compute in match YdJ(YaX table4)YloH with Some n=>n|None=>0 end.
Definition table5:=table4|+ (strlit "decode_requests",amount5).
Lemma sound5 F:@Yds F(YaX table5).
Proof.
refine(YmM _ _ _(Yh guestFn_decode_requests)_ _(sound4 F)_ _).
- vm_compute;reflexivity.
- refine(YBe cap _(sound4 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_requests body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YloD _ YloH _ row5 _(YloL _ _ _ _(YloO F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye6 _(sound4 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount6:=Eval vm_compute in match normal_quote_using cap(YaX table5) (Yh guestFn_decode_stateless_input)with Some n=>n|None=>0 end.
Print amount6.
Definition row6:=Eval vm_compute in match YdJ(YaX table5)YloI with Some n=>n|None=>0 end.
Definition table6:=table5|+ (strlit "decode_stateless_input",amount6).
Lemma sound6 F:@Yds F(YaX table6).
Proof.
refine(YmM _ _ _(Yh guestFn_decode_stateless_input)_ _(sound5 F)_ _).
- vm_compute;reflexivity.
- refine(YBe cap _(sound5 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_stateless_input body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YloD _ YloI _ row6 _(YloL _ _ _ _(YloP F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(Ye6 _(sound5 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
End Qdsg.

Module Qdsh.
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
Import Qa1 QU QT Qa01 QbS QeX QtP Qc9 Qat QQ QN Qc2.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qis Qa0i QpD QcV Qmk.
Import panProps.
Import Qa31 QaZ Qaw Qay Qyo QxH Qa00.
Local Opaque evaluate Yi.
Import Qa1h Qa4 Qa0m Qa32 Qa33 QoW Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QoW QNr QBr QOZ Qp1 QeX QpD Qgq.

Import Qa39 QJ Qvx Qzl Qa3d QeM Qlh QdS7 Qdsg QG Qsj.
Definition decoder_call_price:=Eval vm_compute in match YdJ(YaX table6)Yahw with Some k=>k|None=>0 end.
Example decoder_call_quote:YdJ(YaX table6)Yahw=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YI Y7Q+1823)+(YI Yaci+(Yab3+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):
mapped s ->sh_memaddrs s=sharedDomain ->
Qc9.YbL s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Y7Q Yaci).
apply YsB.
- apply YaXD;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
intros r t k;exact(Yaau(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YQ _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_&Sh&_).
unfold Yaci;apply YaKs with(post:=fun _=>True);[exact Mm| |].
+intros ps p ret ls D;rewrite input_blob_decl in D;injection D as<- <- <-;split;[|auto].
exact(Yab4(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+intros u ls Mu _ r t k;exact(Ye6 _(sound6 F)_ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
Definition caught_decode_price:=YI Ygn+(mapped_host_price+Yai6).
Lemma caught_decoder_work {F}:@YaiD F Ygn caught_decode_price.
Proof.
intros s M D;apply YaKk;[exact M| |exact Yai7].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _<- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
Definition main_marks(p:prog 64):option N:=match p with
|panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price
|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YaXJ p else None
|DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some Yai8 else None
|_=>None end.
Definition main_clear_price:=YI Ya1l+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ya1m=
[(Ya1l,main_clear_price);(Ygn,caught_decode_price);(Ya1c,Yai8)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=
if bool_decide(f=strlit "htr_new_payload_request")then Some hash else
if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaX YaiB f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ya1m.
Definition main_tail_fixed:=Eval vm_compute in caught_decode_price+1886.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+Yai8))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change Yai8 with 1317.
assert(E:main_tail_fixed=caught_decode_price+1886)by(vm_compute;reflexivity);rewrite E;lia.
Qed.
Local Opaque YaX YaiB main_marks caught_decode_price Yl24 mapped_host_price.
Theorem initial_main {F} root(start:state 64 F)hash verify:
sh_memaddrs start=sharedDomain ->
Yb2 root start(Yh guestFn_htr_new_payload_request)hash ->
Yb2 root start(Yh guestFn_verify_stateless_new_payload)verify ->
Yb2 root start(Yh guestFn_main) (Yl24+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Yl22 _ _ _ _ checked_initial).
apply(Y5W main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Yfi;exact(YaiC _ _ _ _ _ D Q).
- apply YUJ;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Yfi;intros s r t k M;exact(YaXH s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yaj9 _ _ _ _ Reach)Shared)r t k).
+apply Yfi,Yai9.
- apply Yair.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl27/\phase_ok Main(Yl24+main_tail_fixed).
Proof.
split;[exact Yl29|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(initial_main QG.entry_call(set_clock k s0)hash verify(Yali guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.

Print main_tail_fixed.
End Qdsh.

Module Qdsi.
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
Import Qa1 QU QT Qa01 QbS QeX QtP Qc9 Qat QQ QN Qc2.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qis Qa0i QpD QcV Qmk.
Import panProps.
Import Qa31 QaZ Qaw Qay Qyo QxH Qa00.
Local Opaque evaluate Yi.
Import Qa1h Qa4 Qa0m Qa32 Qa33 QoW Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QoW QNr QBr QOZ Qp1 QeX QpD Qgq.

Import Qa39 QJ Qvx Qzl Qa3d QeM Qlh QdS7 Qdsg QG Qsj QdLU Qdsh Qaa.
Import ListNotations.
 
Definition YloW:=[strlit "evm_init";strlit "fork_init"].
Definition YloX:=List.fold_left requote YloW Yl21.
Lemma YloY {F}:@Yds F(YaX YloX).
Proof.
intros f ps p ret price D Q s r t k M.
assert(Env:YiY p s(YaX Yl21)).
{ intros g args body sh n L V. apply Yfi.
exact(Yl22 _ _ _ _ _ L V). }
exact(YkV3 p s YloW Yl21 Env f ps p ret price D Q s r t k(reached_root _ _)M).
Qed.
Definition YloZ:=fine_prefix 14(YaX YloX) (Yh guestFn_main).
Definition short_price:N:=Eval vm_compute in match fst YloZ with Some v=>v|None=>0 end.
Print short_price.
Example short_checked:YloZ=(Some short_price,Ya1m).
Proof. vm_cast_no_check(eq_refl(Some short_price,Ya1m)). Qed.
Local Opaque YaX YaiB main_marks caught_decode_price short_price mapped_host_price.
Theorem Yloa {F} root(start:state 64 F)hash verify:
sh_memaddrs start=sharedDomain ->
Yb2 root start(Yh guestFn_htr_new_payload_request)hash ->
Yb2 root start(Yh guestFn_verify_stateless_new_payload)verify ->
Yb2 root start(Yh guestFn_main) (short_price+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ YloY _ _ _ _ short_checked).
apply(Y5W main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Yfi;exact(YaiC _ _ _ _ _ D Q).
- apply YUJ;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Yfi;intros s r t k M;exact(YaXH s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yaj9 _ _ _ _ Reach)Shared)r t k).
+apply Yfi,Yai9.
- apply Yair.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl27/\phase_ok Main(short_price+main_tail_fixed).
Proof.
split;[exact Yl29|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(Yloa QG.entry_call(set_clock k s0)hash verify(Yali guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
End Qdsi.

Module Qdsj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa19 Qa1C Qa0Z QfR Qa0X QaD Qa0 QbL Qa18 Qa0n QaP Qa6 Qa1D.
 
Definition due {F} (mode:N)(t:state 64 F):N:=
if mode=? 1 then 875 else
if mode=? 0 then if bool_decide(Ya t Ygv(n2w 2))then 1 else 221 else 221.
Lemma Ylob {F}(t:state 64 F):due 0 t<=221.
Proof. unfold due;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 875 else if mode=? 2 then 1096 else 0.
Definition balance(bytes:N)fs mode:=204*bytes+366*chain_work fs+pending mode+221.
Lemma reserved_push p q floor fs f:
floor<=q ->q+88<=p ->
balance(q-floor) (f::fs)2+875<=balance(p-floor)fs 1.
Proof. unfold balance;cbn[chain_work];destruct f;cbn[Ya9x];change(pending 2)with 1096;change(pending 1)with 875;lia. Qed.
Theorem reserved_iteration {F} (s t:state 64 F)hp fp sp root fs:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Ya s YbJ root ->Ya s Ygv(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd Ylq,s)=(None,t) ->
exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\
YaL t hp' fp sp' /\ YbI hp' fp sp' /\ Ya t YbJ root' /\
Ya t Ygv(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\
branch_owners(memory t)root' fs' (w2n hp') /\
((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\
balance(w2n sp'-w2n fp)fs' mode+875<=balance(w2n sp-w2n fp)fs 1.
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaHe s Mode)in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(args&pc&ls&rt&val&z&u&Args&L&Run&Tail& ->).
rewrite(proj1 M)in L.
destruct(YaHc _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next&Rise&Post).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in*.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbJ root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
match goal with|- ?goal=>assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->w2n child+32<=w2n next ->
YaL z next fp sp ->YbI next fp sp ->
witness_chain(memory z) (w2n sp)scratchEnd root fs ->branch_owners(memory z)root fs(w2n next) ->goal)end.
{ intros child Val Bound Pt Ot Ch Own;rewrite Val in D.
pose proof(YaHf entry u child D Tail)as ->.
exists next,sp,root,fs,0;split;[exact Rise|split;[exact Pt|split;[exact Ot|]]].
assert(Done:forall k w,strlit "d"<>k ->Ya(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry))k w ->
Ya(YcQ s(set_var Ygv(ValWord(n2w 0)) (set_var(strlit "result") (ValWord child)entry)) (strlit "d"))k w)
by(intros;apply YcJ;assumption).
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Ch|split;[exact Own|split]]].
- right;left;split;[reflexivity|exists child;split;[apply Done;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact Bound]].
- unfold balance;change(pending 1)with 875;change(pending 0)with 0;lia. }
destruct Post as[(Val&Pt&Ot&Ch&Own)|[(child&Val&Room&Pt&Ot&Ch&Own)|(f&New&q0&V0&Owner&Own)]].
- apply(Child(n2w 0)Val);try assumption;change(32<=w2n next);destruct Ot as(Floor&_);change(2701131776<=w2n next)in Floor;lia.
- apply(Child child Val);try assumption;lia.
- destruct New as(q&Val&NZ&Floor&Room&Pt&Ot&Fields&Ch).
rewrite Val in V0;injection V0 as<-;rewrite Val in D.
pose proof(YaHg entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_&_&_&_&B&_);exact B).
destruct(YaAH entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(Live&Top' &Mode' &Slot&G&Rank).
pose proof(YaHK entry u(ValWord(n2w 1))q root(w2n sp)scratchEnd fs f(w2n next)D T NZ Room Lim ltac:(vm_compute;discriminate)Fields Owner Ch Own Install)as Owners'.
exists next,q,q,(f::fs),2;split;[exact Rise|split;[change(YaL u next fp q);unfold YaL;rewrite G;exact Pt|split;[exact Ot|]]].
split;[apply YcJ;[discriminate|exact Top']|split;[apply YcJ;[discriminate|exact Mode']|split;[exact Live|split;[exact Owners'|split;[left;split;[reflexivity|discriminate]|apply reserved_push;assumption]]]]].
Qed.
End Qdsj.

Module Qdsk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J Qdsj.
Definition Yloc {F} (s:state 64 F)rank:=
(rank=0/\ Ya s go_key(n2w 0)) \/
exists hp fp sp root fs mode,Yzl s hp fp sp root fs mode/\
rank=balance(w2n sp-w2n fp)fs mode.

Lemma Ylod {F} (s t:state 64 F)hp fp sp root rv slot fs:
Yzl s hp fp sp root(BranchFrame slot::fs)0 ->
Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->
evaluate(snd Ylq,s)=(None,t) ->
exists rank,rank+due 0 t<=balance(w2n sp-w2n fp) (BranchFrame slot::fs)0/\ Yloc t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(w2n sp-w2n fp)
M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(balance(w2n sp-w2n fp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold balance;cbn[chain_work Ya9x];change(pending 0)with 0.
- change(pending 2)with 1096.
assert(Z:due 0 t=1)by(unfold due;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(Ylob t);lia. }
split;[exact(YQ _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.

Lemma Yloe {F} (s t:state 64 F)hp fp sp root fs mode:
Yzl s hp fp sp root fs mode ->evaluate(snd Ylq,s)=(None,t) ->
exists rank,rank+due mode t<=balance(w2n sp-w2n fp)fs mode/\ Yloc t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(w2n sp-w2n fp)M P O Top Md Cap Ch Own Run)
as(next&mode&_&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(balance(w2n sp-w2n fp) (f::fs)mode);split;[|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
{ unfold Yon in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold balance;change(due 2 t)with 221;change(pending 2)with 1096;try change(pending 1)with 875;try change(pending 0)with 0;lia. }
unfold Yzl;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAA s Md Top)in Run.
destruct(YcX _ _ _ _ Run)as(w& [= <-] & ->).
exists 0;split;[unfold balance;match goal with|-context[due 0 ?u]=>pose proof(Ylob u)end;lia|left;split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(Ylod s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(w2n sp-w2n fp)
M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(balance(w2n sp-w2n fp)fs 0);split;[unfold balance;cbn[chain_work Ya9x];pose proof(Ylob t);lia|right;exists(Yab hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(reserved_iteration s t hp fp sp root fs M P O Top Md Ch Own Run)
as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
exists(balance(w2n sp'-w2n fp)fs' mode);split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Yzl;repeat first[assumption|split].
Qed.
End Qdsk.

Module Qdsl.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaP QQ Qat QaE Qc7 QxA QbS QcV Qc9.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Fixpoint changed_quote key env(p:prog 64):option N:=
if framed key p then Some 0 else
match p with
|Dec _ _ _ b=>option_map(N.add(YI p)) (changed_quote key env b)
|Seq a b=>if framed key a then
match YdJ env a,changed_quote key env b with
|Some i,Some j=>Some(1+(i+j)) |_,_=>None end
else YdJ env p
|If _ a b=>match changed_quote key env a,changed_quote key env b with
|Some i,Some j=>Some(YI p+N.max i j) |_,_=>None end
|_=>YdJ env p
end.
Lemma Ylof {F} key env: @Yds F env ->forall p n,
changed_quote key env p=Some n ->forall(s t:state 64 F)k,mapped s ->
evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key<>FLOOKUP(locals s)key ->
source_work YI p s=Some k ->k<=n.
Proof.
intros Prices;fix IH 1;intros p n Q s t k M E D W.
replace(changed_quote key env p)with
(if framed key p then Some 0 else match p with
|Dec _ _ _ b=>option_map(N.add(YI p)) (changed_quote key env b)
|Seq a b=>if framed key a then match YdJ env a,changed_quote key env b with
|Some i,Some j=>Some(1+(i+j))|_,_=>None end else YdJ env p
|If _ a b=>match changed_quote key env a,changed_quote key env b with
|Some i,Some j=>Some(YI p+N.max i j)|_,_=>None end
|_=>YdJ env p end)in Q by(destruct p;reflexivity).
destruct(framed key p)eqn:Fr.
{ exfalso;apply D;exact(Ybk key p Fr s t None E Logic.I). }
destruct p;try exact(Ye6 _ Prices _ _ Q s None t k M E ltac:(discriminate)W).
- destruct(changed_quote key env p)as[a|]eqn:A;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try discriminate E.
rewrite<-Ybb in W.
match type of W with context[source_work _ _ ?u] =>
destruct(YaN YI p u)as[j J];rewrite J in W;
destruct(evaluate(p,u))as[r z]eqn:B;injection E as -> <-;
assert(L:j<=a)by(refine(IH _ _ A u z j M B _ J);intro Same;apply D;
eapply(Ya7S key m s z);[exact Same|];intros Diff;
cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
end.
injection W as<-;lia.
- destruct(framed key p1)eqn:Left;[|exact(Ye6 _ Prices _ _ Q s None t k M E ltac:(discriminate)W)].
destruct(YdJ env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(p1,s))as[[r|]u]eqn:L;[discriminate E|].
rewrite<-?Ybb in W.
destruct(YaN YI p1 s)as[i I],(YaN YI p2 u)as[j J].
rewrite I,J in W;injection W as<-.
pose proof(Ye6 _ Prices _ _ A s None u i M L ltac:(discriminate)I).
rewrite<-(Ybk key p1 Left s u None L Logic.I)in D.
pose proof(IH _ _ B u t j(YQ _ _ _ _ L M)E D J).
change(1+(i+j)<=1+(a+b));lia.
- destruct(changed_quote key env p1)as[a|]eqn:A,(changed_quote key env p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(eval s e)as[[[v]|xs|nm xs]|];try discriminate E.
destruct(negb _);rewrite<-Ybb in W;
match type of E with evaluate(?q,_)=_=>
destruct(YaN YI q s)as[j J];rewrite J in W;
first[pose proof(IH _ _ A s t j M E D J)|pose proof(IH _ _ B s t j M E D J)]
end;injection W as<-;lia.
Qed.
End Qdsl.

Module Qdsm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV.

Import Qdsl Qc7.
Definition other:=match snd Ylq with If _ _ b=>b|_=>panLang.Skip end.
Definition get2:=match other with If _ a _=>a|_=>panLang.Skip end.
Definition get0:=match other with If _ _ a=>a|_=>panLang.Skip end.
Definition cheap:=changed_quote Ygv(fun _=>None)get0.


Lemma Ylog:cheap=Some 88.
Proof. vm_compute;reflexivity. Qed.
Lemma Yloh {F} (s t:state 64 F)i a b j:
Ya s Ygv(n2w 0) -> (n2w 0:word 64)<>n2w i ->
evaluate(If(Cmp Equal(Var Local Ygv)(panLang.Const(n2w i)))a b,s)=(None,t) ->
source_work YI(If(Cmp Equal(Var Local Ygv)(panLang.Const(n2w i)))a b)s=Some j ->
exists k,evaluate(b,s)=(None,t) /\source_work YI b s=Some k/\j=4+k.
Proof.
intros M Diff E W.
assert(G:eval s(Cmp Equal(Var Local Ygv)(panLang.Const(n2w i)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(n2w 0=(n2w i:word 64)))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
rewrite(YnV _ _ _ _ G)in E.
destruct(YaN YI b s)as[k K].
exists k;split;[exact E|split;[exact K|]].
rewrite Ybb in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite Ybb in K;rewrite K in W;change(Some(4+k)=Some j)in W;congruence.
Qed.
Lemma Yloi {F}(s t:state 64 F)j:
Ya s Ygv(n2w 0) ->Ya t Ygv(n2w 2) ->mapped s ->
evaluate(snd Ylq,s)=(None,t) ->
source_work YI(snd Ylq)s=Some j ->j<=96.
Proof.
intros S T Map E W.
destruct(Yloh s t 1 YaHd other j S ltac:(discriminate)E W)as[k[A[B ->]]].
destruct(Yloh s t 2 get2 get0 k S ltac:(discriminate)A B)as[h[L[R ->]]].
assert(P:@Yds F(fun _=>None))by(intros f ps p sh n Eq;intros;discriminate).
assert(D:FLOOKUP(locals t)Ygv<>FLOOKUP(locals s)Ygv)by(rewrite S,T;discriminate).
pose proof(Ylof Ygv _ P get0 88 Ylog s t h Map L D R);lia.
Qed.
End Qdsm.

Module Qdsn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qav Qae Qaw Qa0x Qo9 Qay QKJ QrC Qa13 Qa14.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT Qa15 Qak QZ QaK QaG Q7v Qa16 Q8i.
Import Ast.
Import Parameters.
Import QaZ Qa1B Qa1A Qa0b Qa10 QbL Qa1D Qa1I Qa1E Qa18 QfR Qa0Z Qa0X Qa19 QnN Qa0Y Qa0 QfU Qa1J QbW Qat QaE QoW QbS QcV QdUI QdZU QdZV Qfp Qdsj Qdsk Qdsm.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@Ycm F YI(snd Ylq)price.
Hypothesis Max:price<=87400000000000.
Definition Yloj:=100000000000.
Definition scan_cost_from_row n:=YI witness_scan+price+Yloj*n.
Definition running(s:state 64 F)n:=exists d,Yloc s d/\ n=Yloj*d.
Theorem ranked_scan_from_row(s:state 64 F)rank:
Yloc s rank ->forall r t k,evaluate(witness_scan,s)=(r,t) ->r<>Some TimeOut ->
source_work YI witness_scan s=Some k ->k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W.
assert(I:running s(Yloj*rank))by(exists rank;auto).
assert(L:k+owed 0 r t<=YI witness_scan+price+(Yloj*rank)).
{ refine(Yl6E 0 _ _ running price _ _ _ s r t I E Nt _ W).
- intros;lia.
- intros z n v res u(d&Inv& ->)Guard NZ Clock Body Good j J.
destruct Inv as[(_&Stopped)|(hp&fp&sp&root&frames&mode&Config& ->)].
+change(eval z(Cmp NotEqual(Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v))in Guard.
cbn[eval]in Guard;rewrite Stopped in Guard;injection Guard as<-;contradiction.
+pose proof(Paid(dec_clock z)res u j(proj1 Config)Body Good J)as Cost.
destruct res as[exit|].
*destruct exit;try(unfold owed;destruct(resumes _);lia);exfalso;exact(YaHw _ _ Body).
*destruct(Yloe(dec_clock z)u hp fp sp root frames mode Config Body)as(m&Lt&Next).
assert(Bill:j+YI witness_scan<=Yloj*due mode u).
{ assert(S:YI witness_scan<=100)by(vm_compute;discriminate).
unfold due,Yloj;destruct(mode=?1)eqn:Test;[lia|].
apply N.eqb_neq in Test.
destruct Config as(Map&_&_&_&Md&_&_&Kind).
assert(D:n2w mode<>(n2w 1:word 64)).
{ destruct Kind as[(-> &_)|[(-> &_)| ->]];try contradiction;intro Eq;vm_compute in Eq;discriminate. }
pose proof(YlHm(dec_clock z)u j _ Md D Map Body J).
destruct(mode=?0)eqn:Z;[|lia].
destruct(bool_decide(Ya u Ygv(n2w 2)))eqn:U;[|lia].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
pose proof(Yloi(dec_clock z)u j Md U Map Body J);lia. }
exists(Yloj*m);fold witness_scan.
assert(S:0<YI witness_scan)by(vm_compute;reflexivity).
split;[unfold Yloj in*;lia|split;[exists m;auto|unfold Yloj in*;lia]]. }
unfold scan_cost_from_row;lia.
Qed.
Theorem ordered_scan_from_row(s:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
after_declarations s(Yh guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) ->r<>Some TimeOut ->source_work YI witness_scan u=Some k ->k<=scan_cost_from_row(204*(scratchEnd-scratchStart)+1096)).
Proof.
intros M P O;cbn[Yh guestFn__decode_witness_node_body body after_declarations].
intros top[= <-]result[= <-]curp Pval curn Nval mode[= <-]slot[= <-]go[= <-].
match goal with|- forall _ _ _,evaluate(_,?st)=_ ->_=>set(entry:=st)end.
assert(Rank:Yloc entry(balance(w2n sp-w2n fp) []1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold Yzl;split;[exact M|split;[exact P|split;[exact O|]]].
assert(Keys:Ya entry YbJ(n2w 0) /\ Ya entry Ygv(n2w 1)).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact(proj1 Keys)|split;[exact(proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof(ranked_scan_from_row entry _ Rank r t k E Nt W)as Price.
assert(Bound:balance(w2n sp-w2n fp) []1<=204*(scratchEnd-scratchStart)+1096).
{ unfold balance;change(pending 1)with 875;cbn[chain_work];destruct O as(_&_&Low&Ord&High&_);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.


End RowPrice.
End Qdsn.

Module Qdso.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcV Qa5W Qa5Y QBB Qa3I Qa5Z Qa5X QbS Qa0Y Qc9 Qav QT QN QQ Qat QfU Qa1Y Qa0X QbW Qom QJ QdLE.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qqt QdZM QdZP QdLB QxA.

Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa5W Qc9 QT Qav Qa0Y QQ QpD QaE QO8 Qdo0 Qdsn.
Lemma Ylok:decoder_row<=87400000000000.
Proof. vm_compute;discriminate. Qed.
Definition decoder_from_row price:=declaration_work(Yh guestFn__decode_witness_node_body)
(1+scan_cost_from_row price(204*(scratchEnd-scratchStart)+1096)+(1+operand_steps(Var Local(strlit "result")))).
Lemma decoder_from_row_sound {F} price(s:state 64 F)hp fp sp:
@Ycm F YI(snd Ylq)price ->price<=87400000000000 ->
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Qc9.YbL s(Yh guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid Max M P O;apply YVP.
eapply Ya9t;[|exact(ordered_scan_from_row price Paid Max s hp fp sp M P O)].
intros u bound r t k;exact(YaIX witness_scan(Var Local(strlit "result"))u t r k _ bound).
Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:YasY(YaX capped_prices) (YasU(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaX decoder_from_row YasU decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3m F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Ycm F YI(snd Ylq)decoder_row)by exact(Ye6 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@Y9Y F(strlit "_decode_witness_node") (YasU(decoder_from_row decoder_row))).
{ apply(YasX _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YasV F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row Ylok)). }
exact(Yaf7 _ _ _(capped_prices_sound F) (YafF _ _ _(capped_prices_sound F)Node)Yaez _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y8 s) ->
Yb2 root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End Qdso.

Module Qdsp.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QdLE QB5 QkJ QbS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QyV Qdso.
Theorem decoder_capped:YjF decoder_body capped_decoder_price.
Proof.
refine(YbZ _ _ _ Yc3);intros input ctxt s0 k(_&_&_&_&_&_&_&_&_&W).
exact(reached_decoder _ _ W).
Qed.
Definition capped_state_init:N:=Eval vm_compute in match YkeP capped_decoder_price with Some k=>k|None=>0 end.
Print capped_state_init.
Example capped_init_checked:YkeP capped_decoder_price=Some capped_state_init.
Proof. vm_compute;reflexivity. Qed.
Theorem init_capped:phase_ok Init capped_state_init.
Proof. refine(YkSn _ _ _ _ _ decoder_capped);intros start D;exact(YkeQ _ start _ _ capped_init_checked D). Qed.
End Qdsp.

Module Qdsq.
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
Import Qdqk QdsG Qdru QdsI.
Section Free.
Context {a:N} {F:Type}.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with
|crepLang.Tick=>true|crepLang.Seq x y=>ticks_only x&&ticks_only y|_=>false end.
Definition rebate(p:crepLang.prog a):N:=if ticks_only p then 1 else 0.
Fixpoint free_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=
match p with
|crepLang.Dec v e q=>YakR s v e(free_layer lower q)
|crepLang.Seq q r=>sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r)
|crepLang.If e q r=>Ylnx s e q r(free_layer lower q s) (free_layer lower r s)
|crepLang.While e q=>loop_grade(free_layer lower q) (lower p)e q s
|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAB k hc
|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel:nat) :grader:=
match fuel with
|Datatypes.O=>free_layer(fun _ _=>0)
|Datatypes.S n=>free_layer(free_grade n)end.
Definition free_steps p(s:crepSem.state a F) :=free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End Qdsq.

Module Qdsr.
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
Import Qdqk QdsG QdsI.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Import Qdsq.
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint span(p:crepLang.prog a):N:=match p with
|crepLang.Tick=>rate|crepLang.Seq x y=>span x+span y|_=>0 end.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=
match p with
|crepLang.Tick=>1+(post-rate)
|crepLang.Dec _ e q=>comparison_cost e+seg q post
|crepLang.Seq q r=>if ticks_only q then seg r post-span q else seg q(seg r post)
|crepLang.If e q r=>comparison_cost e+N.max(seg q(post+1)) (seg r(post+1))
|crepLang.While e q=>comparison_cost e+2+N.max rate post
|crepLang.Call k name es=>comparisons es+match k with
|None=>fee name-rate|Some(_,None)=>(1+fee name+(post-rate)-rate) |Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end
|crepLang.Return es=>comparisons es+rate
|crepLang.Raise _=>0
|crepLang.Break _|crepLang.Continue _=>rate
|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.

Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with
|crepLang.Tick=>rate-post
|crepLang.Seq x y=>if ticks_only x then span x-seg y post+surplus y post else surplus x(seg y post)
|crepLang.Dec _ _ x=>surplus x post
|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p:crepLang.prog a) :N:=
match p with
|crepLang.Dec _ _ q=>cycles q
|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h
|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
invoice name p<=fee name/\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->
crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+injection E as<- <-;exact(IHp1 _ _ _ L A G).
+exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as<- _;congruence.
Qed.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,
crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
g p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:
table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
free_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn[free_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;congruence. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok ltac:(intros ->;injection E as<- _;congruence))as bound.
unfold invoice in base_p.
assert(paid:N.of_nat(entry_fee name)+lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YAB due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok nt)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma Ylol lower p(s:crepSem.state a F)st:
ticks_only p=true ->crepSem.evaluate(p,s)=(None,st) ->
free_layer lower p s=1/\ rate*(crepSem.clock s-crepSem.clock st)=span p.
Proof.
revert s st;induction p;intros s st T E;try discriminate T;
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- cbn[ticks_only]in T;apply Bool.andb_true_iff in T as[L R]. rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,s))as[[v|]m]eqn:A;[discriminate|].
destruct(IHp1 _ _ L A)as[X Y];destruct(IHp2 _ _ R E)as[U V].
cbn[free_layer span];unfold sequence_price,rebate;rewrite A,X,U,L;split;[reflexivity|].
pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
rewrite<-Y,<-V,<-N.mul_add_distr_l;f_equal;lia.
- destruct(crepSem.clock s=?0)eqn:Z;[discriminate|]. apply N.eqb_neq in Z;injection E as<-.
split;[reflexivity|]. change(rate*(crepSem.clock s-(crepSem.clock s-1))=rate).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;apply N.mul_1_r.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
free_layer lower p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;
try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all:cbn[surplus seg free_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakR. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
unfold rebate.
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay ltac:(intros ->;injection E as<- _;congruence))as left.
destruct o as[o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros[= ->];injection E as<- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as<- <-;cbn[due]in*;lia. }
destruct(ticks_only p1)eqn:T;[destruct(Ylol lower _ _ _ T A)as[One Paid]|].
all:cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold Ylnx. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T;rewrite E;
[specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];
destruct outcome as[[| | | | | | ]|];cbn[due]in*;lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok ltac:(intros ->;injection E as<- _;congruence))as body_bound.
assert(paid:comparison_cost e+free_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHT due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+congruence.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End Qdsr.

Module Qdss.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=
if bool_decide(f=strlit "bswap64")then 1%nat else
if bool_decide(f=strlit "st_le32")then 1%nat else
if bool_decide(f=strlit "st_be32")then 1%nat else
if bool_decide(f=strlit "u256_from_word")then 1%nat else
if bool_decide(f=strlit "u256_is_zero")then 1%nat else
if bool_decide(f=strlit "u256_bit")then 0%nat else
if bool_decide(f=strlit "u256_add_carry")then 1%nat else
if bool_decide(f=strlit "u256_add")then 1%nat else
if bool_decide(f=strlit "u256_sub")then 2%nat else
if bool_decide(f=strlit "mul64x64")then 1%nat else
if bool_decide(f=strlit "u256_mul")then 2%nat else
if bool_decide(f=strlit "u256_mul_full")then 4%nat else
if bool_decide(f=strlit "u256_divmod")then 1%nat else
if bool_decide(f=strlit "u256_div")then 1%nat else
if bool_decide(f=strlit "u256_to_be32")then 1%nat else
if bool_decide(f=strlit "sha256_block")then 66%nat else
if bool_decide(f=strlit "sha256_pair")then 107%nat else
if bool_decide(f=strlit "keccak_f1600")then 242%nat else
if bool_decide(f=strlit "htab_item")then 1%nat else
if bool_decide(f=strlit "fp_mul")then 20%nat else
if bool_decide(f=strlit "fp_sqr")then 13%nat else
if bool_decide(f=strlit "mod_half")then 1%nat else
if bool_decide(f=strlit "ec_double")then 1%nat else
if bool_decide(f=strlit "ec_add_affine")then 1%nat else
if bool_decide(f=strlit "lst_push")then 1%nat else
if bool_decide(f=strlit "stack_pop")then 1%nat else
if bool_decide(f=strlit "rmd_f")then 2%nat else
if bool_decide(f=strlit "blake2_g")then 1%nat else
if bool_decide(f=strlit "p256_fp_mul")then 19%nat else
if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else
if bool_decide(f=strlit "p256_ec_double")then 1%nat else
if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else
if bool_decide(f=strlit "fq_mul")then 35%nat else
if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else
if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else
if bool_decide(f=strlit "bls_fp_add")then 1%nat else
if bool_decide(f=strlit "bls_fp_sub")then 1%nat else
if bool_decide(f=strlit "bls_fp_mul")then 22%nat else
if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else
if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else
if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else
if bool_decide(f=strlit "fp2_set_one")then 1%nat else
if bool_decide(f=strlit "fp2_add")then 2%nat else
if bool_decide(f=strlit "fp2_mul")then 1%nat else
if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else
if bool_decide(f=strlit "fp2_scale")then 1%nat else
if bool_decide(f=strlit "fp6_sub")then 1%nat else
if bool_decide(f=strlit "g1_add")then 1%nat else
if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else
if bool_decide(f=strlit "fn_mul")then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else
if bool_decide(f=strlit "u256_sub")then 1%nat else
if bool_decide(f=strlit "mul64x64")then 1%nat else
if bool_decide(f=strlit "sha256_block")then 49%nat else
if bool_decide(f=strlit "sha256_pair")then 79%nat else
if bool_decide(f=strlit "keccak_f1600")then 137%nat else
if bool_decide(f=strlit "fp_mul")then 15%nat else
if bool_decide(f=strlit "fp_sqr")then 11%nat else
if bool_decide(f=strlit "blake2_g")then 1%nat else
if bool_decide(f=strlit "p256_fp_mul")then 13%nat else
if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else
if bool_decide(f=strlit "fq_mul")then 27%nat else
if bool_decide(f=strlit "op_dispatch")then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=
if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "compute_jumpdests")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a||calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q
|_=>false end.
Definition cheap(q:prog 64):bool:=match q with
|Seq(Assign _ x _)_=>bool_decide(x=strlit "again")
|Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q")
|Dec x _ _ _=>bool_decide(x=strlit "left")
|_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with
|If _ p r=>short_go p||short_go r
|Assign _ x _=>bool_decide(x=strlit "go")
|_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with
|If e p r=>If e(delay p)(delay r)
|Assign _ _ _=>q
|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with
|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t)
|_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=
match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with
|Dec x _ _ _=>bool_decide(x=strlit "mid")
|Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true
|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with
|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O
|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O
|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O
|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O
|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O
|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>
if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) ||
(bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O
|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O
|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b))
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(sparse(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qdss.

Module Qdst.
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
Import Qa4K Qdqk QdsI Qdsq Qdsr Qdss.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))Qdss.down.
Definition fee_step r(f:funname->N):=
let m:=alist_to_fmap(List.map(fun p=>(fst p,invoice f r(fst p) (snd p)))prgs)in
fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee5:=fees 5 26.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=
andb(N.leb(invoice f 5(fst p) (snd p)) (f(fst p))) (N.leb(cycles f 5(snd p))5).
Lemma checked_table:List.forallb(entry_ok fee5)prgs=true/\ fee5(strlit "main")<=5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate5:table_rate fee5 5(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qdss.down)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP Qdss.down name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End Qdst.

Module Qdsu.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Definition reserve(f:funname) :nat:=
if bool_decide(f=strlit "merkleize")then 4%nat else
if bool_decide(f=strlit "run_frames")then 3%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"process_general_purpose_requests"]then 2%nat else
if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"validate_headers";"_decode_witness_node_body";"trie_walk";"sort_elems";"compute_jumpdests";"is_valid_versioned_hashes"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with
|Dec _ _ _ q=>calls_pair q
|Seq a b|If _ a b=>calls_pair a||calls_pair b
|Call _ f _=>bool_decide(f=strlit "sha256_pair")
|DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q
|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 1%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with
|Dec v sh e q=>Dec v sh e(mark n q)
|Seq a b=>Seq(mark n a)(mark n b)
|If e a b=>If e(mark n a)(mark n b)
|While e q=>While e(prefix(toll n q)(mark n q))
|Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es
|DecCall v sh f es q=>DecCall v sh f es(mark n q)
|_=>p end.
Definition stamp(d:decl 64):=match d with
|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;
body:=mark(reserve(name f))(body f);fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qdsu.

Module Qdsv.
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
if bool_decide(n=strlit "sha256_block")then 25%nat else
if bool_decide(n=strlit "sha256_pair")then 43%nat else
if bool_decide(n=strlit "fq_mul")then 8%nat else O.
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
End Qdsv.

Module Qdsw.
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
Import Qdsv.
Lemma expression_clock_witness {a F} ps price(s:crepSem.state a F)t ctxt l ck st:
YakB ps=Some price ->rels s t ctxt l ->
evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->
crepSem.clock s=clock st ->ck=price.
Proof. exact(Qa47.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a:N} {F:Type}.

Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n:
simulation_within c1 s m ->
(forall u,crepSem.evaluate(c1,s)=(None,u) ->simulation_within c2 u(n u)) ->
simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H.
rewrite crepSem.fcl_evaluate in H.
destruct(crepSem.evaluate(c1,s))as[r1 st]eqn:E1.
assert(ok:r1<>Some crepSem.Error)by(intros ->;injection H as<- _;exact(Hne eq_refl)).
destruct(first r1 st t ctxt l E1 ok Hr)as(ck1&t1&B1&T1&R1&R2&R3&R4&P1).
destruct r1 as[r|].
- injection H as<- <-. exists ck1,t1;split; [exact B1|]. split.
+cbn[compile];rewrite ev_Seq,T1. destruct r;reflexivity.
+repeat(split; [assumption|]);exact P1.
- cbn[nc_res nc_post]in T1,P1.
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))
as(ck2&t2&B2&T2&S1&S2&S3&S4&P2).
exists(ck1+ck2),t2;split; [lia|]. split.
+assert(ok1: (None:option(result a))<>Some TimeOut)by discriminate.
pose proof(evaluate_add_clock_eq _ _ _ _ ck2(conj T1 ok1))as T.
rewrite set_clock_set_clock in T;cbn[clock set_clock]in T;rewrite<-N.add_assoc in T.
cbn[compile];rewrite ev_Seq,T;exact T2.
+repeat(split; [assumption|]);exact P2.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem branch_simulation(s:crepSem.state a F)e c1 c2 m n:
simulation_within c1 s m ->simulation_within c2 s n ->
simulation_within(crepLang.If e c1 c2)s(branch_price s e m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold branch_price.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
set(c:=if negb(bool_decide(w=n2w 0))then c1 else c2)in H.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l np le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose:simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')
as(ck2&t1&B&T&Q1&Q2&Q3&Q4&P).
assert(Hbr:forall k,evaluate(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),
set_clock(clock t+ (ck1+k))t) =
let '(r,s0) :=cut_res l(evaluate(compile ctxt l c,set_clock(clock st+k)st'))
in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros k. assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_nested_app _ _ _ _(ev_add1 _ _ _ _ _ E Hnt k)). cbn[nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _(Word w))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn;cbn[evaluate_body].
cbn[set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct(decide(tmp=tmp))as[_|]; [|congruence]. cbv beta iota zeta.
cbn[word_cmp]. unfold c. destruct(negb _);reflexivity. }
destruct res as[r|].
- exists(ck1+ck2),t1. split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T.
destruct r;reflexivity.
+repeat(split; [assumption|]). exact P.
- cbn[nc_res nc_post]in T,P.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T Hnt 1)as T1.
exists(ck1+ (ck2+1)),
(dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1+1)t1))).
split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with false
by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. apply ev_Skip.
+split.
{ destruct Q1 as(A1&A2&A3&A4&A5&A6&A7). unfold state_rel. loop_cbn.
repeat split;try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem declaration_simulation(s:crepSem.state a F)v e prog b:
(forall w,crepSem.eval s e=Some w ->
let u:=crepSem.set_locals(crepSem.locals s|+ (v,w))s in simulation_within prog u(b u)) ->
simulation_within(crepLang.Dec v e prog)s(YakR s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold YakR.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as<- _;congruence].
set(sv:=crepSem.set_locals(crepSem.locals s|+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as<- <-.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l p le tmp nl
(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1:=set_var tmp(wlab_wloc value)st).
assert(Hvt:vmax ctxt<tmp)by lia.
assert(Hr1:rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)
as(ck2&t1&bound&T&Q1&Q2&Q3&Q4&P).
exists(ck1+ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].

assert(Hpost: (r0=NONE \/ (exists n,r0=SOME(crepSem.Break n)) \/
(exists n,r0=SOME(crepSem.Continue n))) ->
locals_rel ctxt l(crepSem.res_var(crepSem.locals st0)
(v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' :locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0&Hn0&Hn0d&_).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t:n0<>tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog)
(set_clock(clock st1+ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res];
[left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
split.
{ cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn[dec_ctxt vmax];pose proof(proj1(proj2 R5)_ _ Hn0);lia].
intros v' m Hf. cbn[dec_ctxt vars]in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct(decide(v=v'))as[->|Hne'].
- injection Hf as<-. exact Hn0t.
- intros Heq. apply Hne'. rewrite<- Heq in Hf.
exact(proj1 R5 v v' n0 n0(conj Hn0(conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in*. rewrite domain_insert.
right;exact Hn0d. }
destruct r0 as[[]|];cbn[nc_post];try exact Logic.I.
- congruence.
- apply Hpost;right;left;eexists;reflexivity.
- apply Hpost;right;right;eexists;reflexivity.
- apply Hpost;left;reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a:N} {F:Type}.
Variable e:crepLang.exp a.
Variable c:crepLang.prog a.
Variables budget body:crepSem.state a F ->N.
Theorem while_step s limit:
(forall w,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->
simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) ->
(crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=limit) ->
(forall w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->
crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body(crepSem.dec_clock s)+YHT r(budget st)<=limit/\
((r=None \/r=Some(crepSem.Continue 0)) ->simulation_within(crepLang.While e c)st(budget st))) ->
simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price YaE8.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
assert(Hk:crepSem.clock s=clock t)by apply(rels_clock _ _ _ _ Hr).
assert(Hsub:domain l SUBSET domain(locals t))by apply Hr.
destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(negb(bool_decide(w=n2w 0)))eqn:Ew.
- destruct(crepSem.clock s=? 0)eqn:Ec.
+  
injection H as<- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+  
apply N.eqb_neq in Ec.
set(u:=dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru:rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' :crepSem.eval(crepSem.dec_clock s)e=SOME(panSem.Word w))
by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt+1)l np le tmp nl
(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne:r<>SOME crepSem.Error)
by(intros ->;cbn in H;injection H as<- _;congruence).
assert(nw:w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(YaE8 _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')
as(ck2&t2&B2&T&Q1&Q2&Q3&Q4&P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop:forall K,evaluate(Loop l(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,set_clock(clock t+ (ck1+K))t) =
match(let '(r,s0) :=cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),
set_clock(clock st' +K)st'))in
match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end)with
| (NONE,s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Continue 0),s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;
If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0)l]))l,s)
| (SOME(Break 0),s) =>cut_res l(NONE,s)
| (res,s) => (exit_loop res,s)
end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite<- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt:forall r',q=SOME r' ->r' <>TimeOut ->
forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2+j))st') =
(q,set_clock(clock t2+j)t2))
by(intros r' ->Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | |k|k|vs|eid|f]|];subst q.
*congruence.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct k as[|k].
-- injection H as<- <-.
exists(ck1+ (ck2+1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne
(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))
as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YHT]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-  
injection H as<- <-.
set(u:=set_locals(inter(locals t)l)t).
assert(Hru:rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt+1)l np le tmp nl
(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))
as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(YakG e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' :=set_var tmp(Word w)st).
assert(Hl2:locals_rel ctxt l(crepSem.locals s) (locals st'))
by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
assert(wz:w=n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
pose proof Ee as zero_guard;rewrite wz in zero_guard;pose proof(exit_price ltac:(congruence))as exit_bound.
exists(ck1+2), (set_locals(inter(locals st')l)st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace(clock t+ (ck1+2))with(clock t+ ((ck1+1) +1))by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change(set_locals(inter(locals t)l)t)with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn[cut_res IS_SOME]. cbv beta iota.
change(set_clock(clock st+1) (set_var tmp(Word w)st))with(set_clock(clock st' +1)st').
apply cut_exit. apply Hl2. }
split; [unfold st';srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut;exact Hl2.
Qed.
Hypothesis priced_body:forall s,simulation_within c s(body s).
Hypothesis exit_price:forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->
comparison_cost e+2<=budget s.
Hypothesis YaE8:forall s w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->
crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body(crepSem.dec_clock s) +YHT r(budget st) <=budget s.
End WhilePrice.
End Qdsw.

Module Qdsx.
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

Import Qa48 Qa49.
Local Open Scope fmap_scope.
Import Qa4E Qdsv.
Section Calls.
Context {a:N} {F:Type}.
Definition priced_execution p(s:crepSem.state a F)budget:=
forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->
exists ck q u,ck<=budget/\
evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\
state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\
q=nc_res res/\ nc_post ctxt l res s1 u.
Lemma execution_price p s b:priced_execution p s b<->simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q&u&B&E&S&M&G&C& -> &P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u&B&E&S&M&G&C&P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:
evaluate(compile ctx live p,set_clock n t)=(q,u) ->
evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s:crepSem.state a F)caltyp fname argexps callee handler:
(forall p st,call_entry s fname argexps p st ->simulation_within p st callee) ->
(forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) ->call_entry s fname argexps p st ->
crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->
simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->
simulation_within(crepLang.Call caltyp fname argexps)s
(comparisons argexps+ (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) +callee+YAB caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea;
[|injection H as<- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))
as[[prog0 newlocals]|]eqn:Elc; [|injection H as<- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns=? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as<- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE=>false|SOME(rts,_) =>negb(ALL_DISTINCT rts)end)
eqn:Ert; [injection H as<- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1&R2&R3&R4&R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc&len&Hf&Hlen&_).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt+1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)
as(ck1&st2&Eargs&Hgv&S1&S2&S3&S4&S5&Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee:ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta:YakM(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite<-(N.add_0_r(comparisons argexps));apply YakN; [apply YakL;eapply YakF; [apply Forall_forall;intros;apply YakG|exact C]|apply YakP]. }
pose proof(YakI _ _ delta _ _ _ E).
assert(same:clock t=clock st2)by(rewrite<- (rels_clock _ _ _ _ Hr0);apply S1).
cbn[clock set_clock]in*;lia. }
assert(Hdest:find_lab ctxt fname=loc)by(unfold find_lab;rewrite Hf;reflexivity).
rewrite Hdest.
set(lns:=GENLIST I len)in*.
set(nargs:=gen_temps tmp(LENGTH les))in*.
set(env:=fromAList(ZIP(lns,MAP wlab_wloc args))).
set(nctxt:=ctxt_fc(target ctxt) (funcs ctxt)ns lns).
set(body:=ocompile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert(Hlns:LENGTH lns=len)by(unfold lns;apply LENGTH_GENLIST_c).
assert(Hcode2:lookup loc(code st2) =SOME(lns,body)).
{ destruct(proj2 S4 fname ns _ Ebill)as(loc' &len' &Hf' &Hlen' &Hlook').
rewrite Hf in Hf'. injection Hf' as<- <-. exact Hlook'. }
assert(Hfind:forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =
SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' :forall k,get_vars nargs(set_clock k st2) =SOME(MAP wlab_wloc args))
by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk:crepSem.clock s=clock st2)by apply S1.
assert(Hsub:domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq:forall extra rt1 rt2,
evaluate(nested_seq(p++MAP2 Assign nargs les++ [Call rt1(SOME loc)nargs rt2]),
set_clock(clock t+ (ck1+extra))t) =
let '(r,s0) :=evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2+extra)st2)in
match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd:forall rts,ALL_DISTINCT rts=true ->
ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt+1)) =true)
by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s=? 0)eqn:Eck.
{  
injection H as<- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YAB];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YAB];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with true
by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>
destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb:=sb0)in*end.
set(tb:=set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb:rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl:ALL_DISTINCT lns=true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_&_&Hm). exact Hm. }
assert(Hm:MAP(crepSem.eval s)argexps=MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' :FLOOKUP(funcs ctxt)fname=SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1:LENGTH ns=LENGTH lns)by lia.
assert(HL2:LENGTH args=LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc
(conj Edn(conj Hdl(conj HL1(conj HL2
(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))
as(C1&C2&C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne:rb<>SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as<- _. congruence. }
assert(entered:call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)
Eb Hrbne Hrb)as(raw&q&t1&B2&T0&Q1&Q2&Q3&Q4&Eq&P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),
set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq:forall j,q<>NONE -> (forall n,q<>SOME(Break n)) ->
(forall n,q<>SOME(Continue n)) ->q<>SOME TimeOut ->
evaluate(body,set_clock(clock st2 - 1+ (ck2+j)) (set_locals env st2)) =
(q,set_clock(clock t1+j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0:q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->
evaluate(body,set_clock(clock st2 - 1+ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | |k|k|retvs|eid|f]|];cbv beta iota in H;subst q.
- congruence.
-  
injection H as<- <-. exists(ck1+ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
- cbn in H. injection H as<- _. congruence.
-  
destruct caltyp as[[rts hdl]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs=? LENGTH rts)eqn:Elr;cbn[negb]in H;
[|injection H as<- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers;
[|injection H as<- _;congruence].
injection H as<- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)
as(nl' &Enl&Lnl&Hdom&Hdist).
assert(Hrv:rt_vars(vars ctxt)rts(vmax ctxt+1) =nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)
ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X:=set_vars nl' (MAP wlab_wloc retvs)
(set_locals(inter(locals st2)l) (set_clock(clock t1+1)t1))).
assert(HX:domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in*. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1+ (ck2+1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2+1)_ env body _ _(Hgv' _) (Hfind _)
ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true
by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>
replace(clock x=? 0)with false
by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
*split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite<- Elr. reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
destruct caltyp as[[rts[[eid' ph]|]]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en:=vmax ctxt+1).
set(cpe:=compile ctxt l ph).
set(L2:=inter(locals st2)l).
assert(Hlook:forall k,lookup en(locals(set_var en(Word eid)
(set_locals L2(set_clock k t1)))) =SOME(Word eid)).
{ intros k. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide(en=en)); [reflexivity|congruence]. }
destruct(bool_decide(eid=eid'))eqn:Eeq.
*apply bool_decide_spec in Eeq. subst eid'.
set(sh:=crepSem.set_locals(crepSem.locals s)stb).
set(th:=set_var en(Word eid) (set_locals L2 t1)).
assert(Hrh:rels sh th ctxt l).
{ split; [unfold th,sh;pose proof Q1 as Q1';srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut;exact S5|unfold en;lia]. }
assert(Hlth:crepSem.eval_lt(ph,sh) (crepLang.Call(SOME(rts,SOME(eid,ph)))fname argexps,s)).
{ pose proof(crepSem.evaluate_clock _ _ _ _ Eb)as Hcb.
unfold crepSem.eval_lt. cbn[fst snd]. left. unfold sh,sb in*.
cbn[crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock]in*. lia. }
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)
as(ck3&q3&t3&B3&T3&W1&W2&W3&W4&Eq3&P3).
assert(Hev:forall E3,evaluate(Seq Tick cpe,
set_var en(Word eid) (set_locals L2(set_clock(clock t1+ (1+ck3+E3))t1))) =
evaluate(cpe,set_clock(clock th+ (ck3+E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with|- context[(?x=? 0)] =>
replace(x=? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with|- evaluate(?p, ?x) =evaluate(?p, ?y) =>
replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1+ (ck2+ (1+ck3+0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+0))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. replace(ck3+0)with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++repeat(split; [assumption|]). exact P3.
-- assert(Hres:res=NONE)by(destruct res as[[]|];cbn in Eq3;congruence).
subst res. cbn[nc_post]in P3.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T3 Hnt 2)as T3'.
set(Y:=set_locals(inter(locals t3)l)t3).
exists(ck1+ (ck2+ (1+ck3+2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3:domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3+2)t3)with(set_clock(clock(set_clock(clock t3+1)t3) +1)
(set_clock(clock t3+1)t3))
by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3+1)t3))l) (set_clock(clock t3+1)t3))
with(set_clock(clock Y+1)Y)
by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in*. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
*injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
-- cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))),
(call_env[] (set_var(vmax ctxt+1) (Word eid)
(set_locals(inter(locals st2)l) (set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
*split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-  
injection H as<- <-. exists(ck1+ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YAB];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)
ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
Qed.
End Calls.
End Qdsx.

Module Qdsy.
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
Import Qdsv Qdsw Qdsx.
Section ExecutionGrade.
Context {a:N} {F:Type}.
Definition grader:=crepLang.prog a ->crepSem.state a F ->N.
Definition call_parts(child:grader) (s:crepSem.state a F) (kind:option(list N*option(word a*crepLang.prog a)))name es:=
match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with
|Some args,Some(ns,p) =>
if crepSem.clock s=? 0 then(0,0)else
let st:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s)in
(child p st,match kind with
|Some(_,Some(eid,h)) =>
match crepSem.evaluate(p,st)with
| (Some(crepSem.Exception ex),u) =>if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0
|_=>0 end
|_=>0 end)
|_,_=> (0,0)end.
Definition loop_grade(body more:crepSem.state a F ->N)e c(s:crepSem.state a F) :=
match crepSem.eval s e with
|Some(panSem.Word w) =>
if negb(bool_decide(w=n2w 0))then
if crepSem.clock s=? 0 then 0 else
let st:=crepSem.dec_clock s in
let '(r,u):=crepSem.evaluate(c,st)in
comparison_cost e+body st+YHT r(more u)
else comparison_cost e+2
|_=>0 end.
Fixpoint grade_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=
match p with
|crepLang.Dec v e q=>YakR s v e(grade_layer lower q)
|crepLang.Seq q r=>sequence_price q s(grade_layer lower q s) (grade_layer lower r)
|crepLang.If e q r=>branch_price s e(grade_layer lower q s) (grade_layer lower r s)
|crepLang.While e q=>loop_grade(grade_layer lower q) (lower p)e q s
|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAB k hc
|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel:nat) :grader:=
match fuel with
|Datatypes.O=>grade_layer(fun _ _=>0)
|Datatypes.S n=>grade_layer(execution_grade n)end.
Definition crep_steps p(s:crepSem.state a F) :=execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower:grader)s k name es:
(forall p st,crepSem.clock st<crepSem.clock s ->simulation_within p st(lower p st)) ->
let '(bc,hc):=call_parts lower s k name es in
simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YAB k hc).
Proof.
intros small. destruct(call_parts lower s k name es)as[bc hc]eqn:parts.
apply reachable_call_simulation.
- intros p st(args&ns&A&L&fuel& ->).
unfold call_parts in parts;rewrite A,L in parts.
pose proof fuel as positive;apply N.eqb_neq in fuel;rewrite fuel in parts;injection parts as<- _.
apply small;cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals];lia.
- intros rts eid h p st u -> (args&ns&A&L&fuel& ->)run.
unfold call_parts in parts;rewrite A,L in parts;pose proof fuel as positive;apply N.eqb_neq in fuel.
rewrite fuel,run in parts;unfold bool_decide in parts;destruct(decide(eid=eid)); [|congruence].
injection parts as _<-. apply small. pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]in*;lia.
Qed.
Lemma layer_sound(lower:grader)cap:
(forall p st,crepSem.clock st<cap ->simulation_within p st(lower p st)) ->
forall p s,crepSem.clock s<=cap ->simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;
try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;
pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply branch_simulation; [apply IHp1|apply IHp2];assumption.
- apply(while_step e p(lower(crepLang.While e p)) (grade_layer lower p)).
+intros;apply IHp;cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock];lia.
+intros guard. unfold loop_grade;rewrite guard;unfold bool_decide;destruct(decide(n2w 0=n2w 0)); [cbn;lia|congruence].
+intros w r st guard nw fuel run;split.
*unfold loop_grade;rewrite guard. unfold bool_decide;destruct(decide(w=n2w 0)); [congruence|].
pose proof fuel as positive;apply N.eqb_neq in fuel;cbn[negb];rewrite fuel,run;lia.
*intros _;apply small;pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock]in*;lia.
- pose proof(call_grade_sound lower s o f es ltac:(intros;apply small;lia))as K. destruct(call_parts lower s o f es);exact K.
Qed.
Lemma execution_grade_sound fuel p s: (N.to_nat(crepSem.clock s)<=fuel)%nat ->
simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s:simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End Qdsy.

Module Qdsz.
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
Import Qdsv Qdsy.
Import string.
Import mlstring.
Open Scope hol_string_scope.
 
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=
match p with
|crepLang.Tick=>1+(post-rate)
|crepLang.Dec _ e q=>comparison_cost e+seg q post
|crepLang.Seq q r=>seg q(seg r post)
|crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1
|crepLang.While e q=>comparison_cost e+2+N.max rate post
|crepLang.Call k name es=>comparisons es+match k with
|None=>(N.of_nat(entry_fee name)+fee name)-rate|Some(_,None)=>1+((N.of_nat(entry_fee name)+fee name)+(post-rate)-rate) |Some(_,Some(_,h))=>3+((N.of_nat(entry_fee name)+fee name)+N.max(post-rate) (seg h post)-rate)end
|crepLang.Return es=>comparisons es+rate
|crepLang.Raise _=>0
|crepLang.Break _|crepLang.Continue _=>rate
|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=
match p with
|crepLang.Dec _ _ q=>cycles q
|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r)
|crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q)
|crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h
|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post
|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->
seg p 0<=fee name/\ cycles p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,
crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->
g p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:
table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->
crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->
grade_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YAB due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YAB due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->
forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->
grade_layer lower p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;
try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];
try solve[eapply call_segment;eassumption].
all:cbn[seg grade_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;
rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;
repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;
injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold YakR. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o as[o|]; [destruct o;injection E as<- <-;cbn[due]in*;lia|]. cbn[due]in left.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok). replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ post C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ post C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YHT due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;
cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;
rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->
crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->
crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End Qdsz.

Module Qdt0.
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
Import Qa4K Qdsv Qdsy Qdsz Qdsu.
Definition join(x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with
|crepLang.Dec n e q=>crepLang.Dec n e(erase q)
|crepLang.Seq x y=>join(erase x) (erase y)
|crepLang.If e x y=>crepLang.If e(erase x) (erase y)
|crepLang.While e q=>crepLang.While e(erase q)
|crepLang.Call(Some(v,Some(k,q)))f es=>crepLang.Call(Some(v,Some(k,erase q)))f es
|_=>p end.
End Qdt0.

Module Qdt1.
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
Import Qa4K Qdqk QdsI Qdsq Qdsr Qdsu Qdt0 Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Section Transport.
Context {F:Type}.
Definition stripped(s:crepSem.state 64 F)k:=
set_clock k(set_code(FMAP_MAP2(fun '(_,(ns,p))=>(ns,erase p)) (code s))s).
Definition follows(g h:@grader 64 F)p(s:crepSem.state 64 F) :=
forall r t k,crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->clock s<=k ->
exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s k)=(r,stripped t l) /\
h(erase p) (stripped s k)<=g p s.
Lemma Ylom(p:crepLang.prog 64):ticks_only p=true->erase p=crepLang.Tick.
Proof.
induction p;cbn[ticks_only];intro H;try discriminate;try reflexivity.
apply Bool.andb_true_iff in H as[L R]. cbn[erase];rewrite IHp1,IHp2 by assumption;reflexivity.
Qed.
Lemma Ylon g h(s:crepSem.state 64 F)p q:
follows(free_layer g) (grade_layer h)p s ->
(forall m,crepSem.evaluate(p,s)=(None,m)->follows(free_layer g) (grade_layer h)q m) ->
follows(free_layer g) (grade_layer h) (crepLang.Seq p q)s.
Proof.
intros P Q r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run;rewrite crepSem.fcl_evaluate in Run.
cbn[erase grade_layer free_layer];unfold sequence_price.
destruct(crepSem.evaluate(p,s))as[a m]eqn:A.
destruct(P a m k A ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)Le)as(j&J&B&C).
unfold join;remember(erase p)as x in B,C|-*.
assert(No:x<>crepLang.Tick ->rebate p=0).
{ intro N;unfold rebate;destruct(ticks_only p)eqn:T;[exfalso;apply N;rewrite Heqx;now apply Ylom|reflexivity]. }
destruct a as[r0|].
- injection Run as<- <-. exists j;split;[exact J|].
assert(N:x<>crepLang.Tick).
{ intros ->;rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[injection B as<- _;contradiction|discriminate]. }
destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z;rewrite No by exact N;destruct x;try congruence; (split;[exact B|lia]). }
replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;reflexivity|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
- destruct(Q m eq_refl r t j Run Good Nt J)as(l&L&D&E).

destruct(classic(x=crepLang.Tick))as[->|N].
+rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[discriminate|]. apply(f_equal snd)in B;cbn[snd]in B.
assert(Eq:stripped s k=stripped m k).
{ change(set_clock k(dec_clock(stripped s k))=set_clock k(stripped m j)).
now rewrite B. }
destruct(Q m eq_refl r t k Run Good Nt ltac:(pose proof(crepSem.evaluate_clock _ _ _ _ A);lia))as(l' &L' &D' &E').
exists l';split;[exact L'|]. rewrite Eq;split;[exact D'|lia].
+destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z in D|-*;rewrite crepSem.evaluate_eqn in D;cbn[crepSem.evaluate_body]in D.
destruct(_=?0);[injection D as<- _;contradiction|].
assert(U:r=None)by exact(eq_sym(f_equal(@fst _ _)D));subst r.
assert(Eq:stripped m j=stripped t j).
{ change(set_clock j(dec_clock(stripped m j))=set_clock j(stripped t l)).
apply(f_equal snd)in D;cbn[snd]in D;now rewrite D. }
exists j;split;[pose proof(crepSem.evaluate_clock _ _ _ _ Run);lia|].
rewrite No by exact N;rewrite<-Eq;destruct x;try congruence; (split;[exact B|lia]). }
exists l;split;[exact L|]. replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;exact D|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
Qed.
End Transport.
End Qdt1.

Module Qdt2.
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
Import Qa4K Qdqk QdsG QdsI Qdsq Qdsr Qdsu Qdt0 Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qdt1 Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Yloo(s:crepSem.state 64 F)k:eval(stripped s k)=eval s.
Proof. unfold stripped;rewrite crepProps.eval_set_clock,crepProps.eval_set_code;reflexivity. Qed.
Lemma Ylop g h(s:crepSem.state 64 F)e p q:
follows(free_layer g) (grade_layer h)p s ->
follows(free_layer g) (grade_layer h)q s ->
follows(free_layer g) (grade_layer h) (crepLang.If e p q)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold Ylnx.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite Yloo.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
- destruct(Q r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
Qed.
Lemma Yloq g h(s:crepSem.state 64 F)v e p:
(forall w,eval s e=Some w ->follows(free_layer g) (grade_layer h)p(set_locals(locals s|+ (v,w))s)) ->
follows(free_layer g) (grade_layer h) (crepLang.Dec v e p)s.
Proof.
intros P r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold YakR.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite Yloo.
destruct(eval s e)as[w|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
set(x:=set_locals(locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,x))as[a u]eqn:A.
pose proof(f_equal fst Run)as R;cbn[fst]in R;subst a.
apply(f_equal snd)in Run;cbn[snd]in Run;subst t.
destruct(P w eq_refl r u k A Good Nt Le)as(l&L&E&D).
exists l;split;[exact L|].
change(set_locals(locals(stripped s k) |+ (v,w)) (stripped s k))with(stripped x k).
fold x in E,D. rewrite E;split;[reflexivity|lia].
Qed.
End Transport.
End Qdt2.

Module Qdt3.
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
Import Qa4K Qdqk QdsI Qdsq Qdsr Qdsu Qdt0 Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qdt1 Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qdt2.
Section Transport.
Context {F:Type}.
Lemma Ylor g h(s:crepSem.state 64 F)e p:
follows(free_layer g) (grade_layer h)p(dec_clock s) ->
(forall m,clock m<clock s ->follows g h(crepLang.While e p)m) ->
follows(free_layer g) (grade_layer h) (crepLang.While e p)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold loop_grade.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite ?crepSem.fcl_evaluate in Run|-*;rewrite Yloo.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _);[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(clock s=?0)eqn:Z;[injection Run as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
change(dec_clock(stripped s k))with(stripped(dec_clock s) (k-1)).
destruct(crepSem.evaluate(p,dec_clock s))as[a m]eqn:A.
assert(Ok:a<>Some crepSem.TimeOut)by(intros ->;injection Run as<- _;contradiction).
assert(Cs:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1)A ltac:(intros ->;injection Run as<- _;contradiction)Ok ltac:(lia))as(j&J&B&C);rewrite B.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
destruct a as[[ | | [|i] | [|i] | | | ]|];cbn[YHT]in*;
try solve[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:destruct(Q m ltac:(lia)r t j Run Good Nt J)as(l&L&D&E);cbn[erase]in D,E;
exists l;split;[exact L|split;[exact D|lia]].
Qed.
End Transport.
End Qdt3.

Module Qdt4.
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
Import Qa4K Qdqk QdsI Qdsq Qdsr Qdsu Qdt0 Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qdt1 Qdt2 Qdt3 Qa4E Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ylos g h(s:crepSem.state 64 F)kind name es:
(forall p m,clock m<clock s ->follows g h p m) ->
follows(free_layer g) (grade_layer h) (crepLang.Call kind name es)s.
Proof.
intros IH r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run.
cbn[grade_layer free_layer];unfold call_parts.
destruct(OPT_MMAP(eval s)es)as[args|]eqn:A;[|injection Run as<- _;contradiction].
unfold lookup_code in Run.
destruct(FLOOKUP(code s)name)as[[ns p]|]eqn:L;[|injection Run as<- _;contradiction].
destruct(andb _ _)eqn:V;[|injection Run as<- _;contradiction].
destruct(match kind with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:K;[injection Run as<- _;contradiction|].
destruct(clock s=?0)eqn:Z;[injection Run as<- _;contradiction|apply N.eqb_neq in Z].
set(x:=set_locals(FEMPTY|++ZIP(ns,args))(dec_clock s))in*.
rewrite crepSem.fcl_evaluate in Run.
destruct(crepSem.evaluate(p,x))as[a m]eqn:P.
assert(X:clock x=clock s-1)by reflexivity.
destruct(IH p x ltac:(lia)a m(k-1)P ltac:(intros ->;injection Run as<- _;contradiction)
ltac:(intros ->;injection Run as<- _;contradiction)ltac:(lia))as(j&J&B&C).
pose proof(crepSem.evaluate_clock _ _ _ _ P).
assert(L':FLOOKUP(code(stripped s k))name=Some(ns,erase p)).
{ unfold stripped;cbn[code set_clock set_code];rewrite FLOOKUP_FMAP_MAP2,L;reflexivity. }
destruct kind as[[rts[[tag q]|]]|];cbn[erase grade_layer free_layer]in*;unfold call_parts;
rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body]in*;rewrite Yloo,A;unfold lookup_code;rewrite L',V;
cbn beta iota in*;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;
change(set_locals(FEMPTY|++ZIP(ns,args))(dec_clock(stripped s k)))with(stripped x(k-1));rewrite B.
all:destruct a as[[ | |n|n|vs|eid|f]|];cbn[YAB]in*;try solve[injection Run as<- _;contradiction].
all:try solve[repeat match type of Run with context[if ?b then _ else _]=>destruct b end;
injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:change(locals(stripped s k))with(locals s).
all:try solve[destruct(negb(LENGTH vs=? LENGTH rts));[injection Run as<- _;contradiction|];
destruct(OPT_MMAP(FLOOKUP(locals s))rts);[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]|injection Run as<- _;contradiction]].
destruct(bool_decide(eid=tag));[|injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
set(z:=set_locals(locals s)m)in*.
destruct(IH q z ltac:(change(clock z)with(clock m);lia)r t j Run Good Nt J)as(l&L0&D&E).
change(set_locals(locals s)(stripped m j))with(stripped z j).
exists l;split;[exact L0|split;[exact D|lia]].
Qed.
End Transport.
End Qdt4.

Module Qdt5.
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
Import Qa4K Qdqk QdsI Qdsq Qdsr Qdsu Qdt0 Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qdt1 Qdt2 Qdt3 Qa4E Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ylot g h(s:crepSem.state 64 F)p:atomic p ->
follows(free_layer g) (grade_layer h)p s.
Proof.
destruct p;cbn[atomic];intros At r t k E Good Nt Le;try contradiction;
cbn[erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;
rewrite ?Yloo;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn[stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as<- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];
try solve[injection E as<- _;contradiction].
injection E as<- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End Qdt5.

Module Qdt6.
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
Import Qa4K Qdqk QdsI Qdsq Qdsr Qdsu Qdt0 Qa4A.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qdt1 Qdt2 Qdt3 Qa4E Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qdt4 Qdt5.
Section Transport.
Context {F:Type}.
Lemma Ylou g h cap:
(forall p(s:crepSem.state 64 F),clock s<cap ->follows g h p s) ->
forall p(s:crepSem.state 64 F),clock s<=cap ->follows(free_layer g) (grade_layer h)p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;
try solve[apply Ylot;exact Logic.I];try solve[apply Ylos;intros;apply IH;lia].
- apply Yloq;intros;apply IHp;exact Le.
- apply Ylon;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply Ylop;[apply IHp1|apply IHp2];assumption.
- apply Ylor.
+apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+intros;apply IH;lia.
Qed.
Lemma Ylov n p(s:crepSem.state 64 F):clock s<=N.of_nat n ->
follows(free_grade n) (execution_grade n)p s.
Proof.
revert p s;induction n;intros p s L;cbn[execution_grade free_grade].
- apply(Ylou _ _ 0);[intros;lia|exact L].
- apply(Ylou _ _(N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem Ylow p(s:crepSem.state 64 F)r t:
crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->
exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s(clock s))=(r,stripped t l) /\
crep_steps(erase p) (stripped s(clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(Ylov(N.to_nat(clock s))p s ltac:(lia)r t(clock s)E Good Nt(N.le_refl _)).
Qed.
End Transport.
End Qdt6.

Module Qdt7.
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
Import Qa4K Qdqk QdsI Qdss Qdst Qdt1 QdsL Qdt6 Qdsq Qdsr Qdt0.
Definition Ylox input mem:=crepSem.set_code(alist_to_fmap Qdss.down)(YDC input mem).
Definition proc64:= (funname*(list N*crepLang.prog 64))%type.
Definition Yloy(f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=
List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition YrO(f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=
FMAP_MAP2(fun '(_,(ns,p))=>(ns,f p))m.
Lemma Yloz f l:YrO f(alist_to_fmap l)=alist_to_fmap(Yloy f l).
Proof.
apply fmap_ext;intro name;unfold YrO,Yloy;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma Ylp0:Yloy erase(Yloy crep_arith.simp_prog Qdss.down)=
Yloy crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl(Yloy crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque Qdss.down FrontendCrep.crep YDC alist_to_fmap FMAP_MAP2.
Lemma Ylp1 {F} (s:crepSem.state 64 F)k c:
YrO erase(YrO crep_arith.simp_prog c)=YrO crep_arith.simp_prog(crepSem.code s) ->
stripped(YID(crepSem.set_clock k(crepSem.set_code c s)))k=
YID(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal(fun d=>crepSem.set_code d(crepSem.set_clock k s))C).
Qed.
Lemma Ylp2 input mem k:
stripped(YID(crepSem.set_clock k(Ylox input mem)))k=
YID(crepSem.set_clock k(YDC input mem)).
Proof.
assert(C:YrO erase(YrO crep_arith.simp_prog(alist_to_fmap Qdss.down))=
YrO crep_arith.simp_prog(crepSem.code(YDC input mem))).
{ rewrite Yakm,!Yloz,Ylp0;reflexivity. }
unfold Ylox. apply Ylp1. exact C.
Qed.
Theorem Ylp3 input mem k r u:
crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(Ylox input mem))=(r,u) ->
r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set(s:=crepSem.set_clock k(Ylox input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YID s)=(r,YID u))in run.
pose proof(free_steps_bound fee5 5 _ rate5(crepLang.Call None(strlit "main") []) (YID s)r(YID u))as B.
assert(C:crepSem.code(YID s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qdss.down)).
{ reflexivity. }
specialize(B C(N.le_0_l _)run ok Nt).
assert(Z:seg fee5 5(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee5(strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 Qdst.checked_table). }
rewrite Z,N.add_0_l in B. destruct(Ylow _ _ _ _ run ok Nt)as(l&_&_&Bound).
change(crepSem.clock(YID s))with k in Bound;unfold s in Bound;rewrite Ylp2 in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End Qdt7.

Module Qdt8.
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
Import Qa4K QcIY QcIZ Qdr5 Qdr6 QdsF Qdqk QdsI QdsL QdsT Qdt7.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import Qnh Qa4o QdsE QdsS.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,
sourceBehaviour input=Terminate out events ->coveredOutcome out ->
exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (Ylox input Y21))=(q,v) /\
q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4o QdsE QdsS.
Lemma charged_inputs cap:covered_clock cap ->local_runs cap ->Ylnw(6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ylp3 _ _ _ _ _ E O Nt)as grade.
destruct(loop_run_at_clock input Y21 target_mem out events cap base YalZ T price src)
as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.


Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import Q09 Qa1v.
Import GasLimit.
Import Submission.
Import Qnh.
End Qdt8.

Module Qdt9.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.

Import QO8.
Local Opaque evaluate.
Definition Ylp4(x:varname):exp 64:=Op asm.Add[Var Local x;panLang.Const(n2w 1)].
Definition is_inc(x:varname)(e:exp 64):bool:=match e with
|Op asm.Add[Var Local y;panLang.Const k]=>bool_decide(x=y) &&bool_decide(k=n2w 1)
|_=>false end.
Lemma Ylp5 x e:is_inc x e=true ->e=Ylp4 x.
Proof.
unfold is_inc;destruct e;try discriminate;
repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold Ylp4;congruence.
Qed.
Fixpoint walk(x:varname)(p:prog 64)(i:bool):option bool:=
match p with
|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i
|Assign Local y e=>if bool_decide(x=y)then
if i then None else if is_inc x e then Some true else None
else Some i
|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end
|_=>None end.
Section Offset.
Variable offset:N.
Hypothesis small:offset=0 \/offset=1 \/offset=2 \/offset=3 \/offset=4.
Definition at_bit {F} x i(st0:state 64 F):=FLOOKUP(locals st0)x=Some(Val(Word(n2w(if i:bool then offset+1 else offset)))).
Lemma advance {F} x p(st0 t:state 64 F)i j:walk x p i=Some j ->
at_bit x i st0 ->evaluate(p,st0)=(None,t)->at_bit x j t.
Proof.
revert st0 t i j;induction p;intros st0 t i j W A E;cbn[walk]in W;try discriminate W;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(bool_decide(x=m))eqn:D;[discriminate|assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate)].
destruct(eval st0 e)as[v|];[destruct(bool_decide(s=shape_of v))|];try discriminate E.
destruct(evaluate(p,_))as[r u]eqn:R. injection E as B<-;subst r.
assert(C:at_bit x i(set_locals(locals st0|+(m,v))st0)).
{ unfold at_bit;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A]. }
specialize(IHp _ _ _ _ W C R).
unfold at_bit;cbn[set_locals locals];destruct(FLOOKUP(locals st0)m);cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact IHp.
- destruct v;try discriminate W.
destruct(bool_decide(x=m))eqn:D.
+apply bool_decide_spec in D;subst m;destruct i;try discriminate W.
destruct(is_inc x e)eqn:L;[apply Ylp5 in L;subst e|discriminate W].
injection W as<-. unfold at_bit in A. cbn[Ylp4 eval extra.OPT_MMAP]in E;rewrite A in E.
assert(Step:((if is_valid_value st0 Local x(Val(Word(n2w(offset+1))))then(None,set_kvar Local x(Val(Word(n2w(offset+1))))st0)else(Some(@panSem.Error 64),st0))=(None,t)))by(destruct small as[H0|[H0|[H0|[H0|H0]]]];rewrite H0 in E|- *;exact E).
clear E;rename Step into E.
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate);injection W as<-.
destruct(eval st0 e);[destruct(is_valid_value _ _ _ _)|];try discriminate E.
injection E as<-;unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
- destruct(walk x p1 i)eqn:B;[|discriminate W].
destruct(evaluate(p1,st0))as[[r|]u]eqn:R;[discriminate E|].
exact(IHp2 _ _ _ _ W(IHp1 _ _ _ _ B A R)E).
Qed.


End Offset.
End Qdt9.

Module QdtA.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
 
Import Qdss QcJ7.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YI p end.
Fixpoint straight(p:prog 64):bool:=match p with
|panLang.Break=>false
|Seq x y|If _ x y=>straight x&&straight y
|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q
|Call(Some(_,Some(_,(_,h))))_ _=>straight h
|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with
|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with
|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with
|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>
bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24)
|_,_=>false end.
Import Qdt9.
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
|Seq x y|If _ x y=>safe b allow x&&safe b allow y
|Dec _ _ _ q=>safe b allow q
|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q
|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h
|DecCall _ _ _ _ q=>safe b allow q
|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).


Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QcJ7.guest_allow f,QcJ7.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 18.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.

Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:
List.forallb(ok b allow)fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->
safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->
valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:
code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->
valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End QdtA.

Module QdtB.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=
let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with
|Seq x y=>front x+N.of_nat(settle x)+front y
|If _ x y=>N.max(front x)(front y)
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q
|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with
|Tick=>false
|Seq x y|If _ x y=>plain x&&plain y
|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q
|While _ q=>plain q&& (front q<=?128)
|_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:
lookup_code orig_table name vs=Some(p,(ls,sh)) ->
(plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite<-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds(s t:state 64 F)c:
evaluate_decls s ds=Some t ->
evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;
try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End QdtB.

Module QdtC.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtB.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->
evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->
exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\
source_work bare(mark n p)(painted s k)=source_work YI p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YI p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:
N.of_nat n<=k ->
evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\
source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite Ybb;cbn[work_layer];rewrite T,<-Ybb,B.
change(YjB 0(Yp7(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End QdtC.

Module QdtD.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtB QdtC.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\
source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[
match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !Ybb;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !Ybb;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!Ybb,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!Ybb,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\
source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\
source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybb;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+injection E as<- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma many_run n p(s:state 64 F)k a m j:
evaluate(p,painted s k)=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\
source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:
N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->
a<>Some panSem.Error ->a<>Some panSem.TimeOut ->
exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\
source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in*;rewrite N.sub_0_r in*;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+destruct(paid_prefix n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+pose proof(many_run(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End QdtD.

Module QdtE.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtD QdtB QdtC.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F):
(n<=5)%nat ->
advances n p(dec_clock s) ->
(forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->
advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybb;cbn[work_layer];unfold Yao;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!Ybb.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)
ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Yli];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;
exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End QdtE.

Module QdtF.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtB QdtC.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False
|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;
cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;
unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;
cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];
repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;
injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !Ybb;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End QdtF.

Module QdtG.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtB QdtC.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):
advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !Ybb;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!Ybb,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!Ybb,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!Ybb,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!Ybb,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F):
(forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!Ybb,W]].
Qed.
End Marked.
End QdtG.

Module QdtH.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtB QdtC QdtE.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.

rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];unfold Yih;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=242)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body
ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as<- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in*.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as<- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=
match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !Ybb;cbn[work_layer];unfold Yih;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=242)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body
ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in*;try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with|-context[negb ?b]=>destruct(negb b);[injection E as<- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)
by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End QdtH.

Module QdtI.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QcJ7.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qdss QdtA Qc7.
Local Open Scope fmap_scope.
Import QdtB QdtC QdtE QdtF QdtG QdtH.
Local Opaque orig_table shadow_table bare YI evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;
try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End QdtI.

Module QdtJ.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G Qa4H QG QfG Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qa4I Qdss.

Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:
evaluate(entry_call,set_clock k s)=(r,t) ->YTP r out ->
semantics s(strlit "main") <>Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as<- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact Yakf|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End QdtJ.

Module QdtK.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G Qa4H QG QfG Qaj.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qa4I Qdss.

Import panProps.
Import QdtJ.
Theorem early_entry input s0 k r t:
evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->
evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->
exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\
evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial:=set_structs[] (sourceInitialState input))in*.
assert(start_rel:pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.


Definition shadow_run input out events cap:=exists s0 res t,
evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\
evaluate(entry_call,set_clock cap s0)=(res,t) /\ YTP res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->
YakW k(sourceInitialState input) (strlit "main")early=
YakW(SUC k) (Yakd input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yakc k _ _ _ _(bytes_in_word*n2w globalsWords)%w
(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
shadow_run input out events cap ->
exists ctx s r t,
decs_stcnames[]later=Some ctx/\
evaluate_decls(set_structs ctx(Yakd input mem ls))later=Some s/\
evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YTP r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:YakW cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold YakW;rewrite early_context,D. unfold YakV;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(Yakh _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End QdtK.

Module QdtL.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Import Qdt9 QdtA QO8.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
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
|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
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
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;
try solve[exact(YaIS _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
|context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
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
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.

Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with
|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 9 q else
if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 9 q else 0
else 0
|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with
|Seq x _=>bonus x st
|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 9 q+second e q st else 0|_=>0 end
|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;
repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;
rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->
credit 9 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 9 p1+ (if doubles x p1 then 3*award 9 p1 else 0) <=award 9 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 9 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 9 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->
evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.

Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->
second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_&&_)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 9 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End QdtL.

Module QdtM.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Import QdtA QO8.
Local Opaque evaluate.
Import QdtL.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->
let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in
(fst(fst(flows 9 a5 p))<=balance)%Z/\
(fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->
f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:
is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=
repeat multimatch goal with H:paid ?p ?s _ _|- _=>
match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;
unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;
let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;
repeat match goal with H:_/\ _|-_=>destruct H end;
try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in*end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);
repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;
repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->
forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;
lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>
pose proof(YDQ q 0 eq_refl st)end;
cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;
cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;
destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;
pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>
destruct(work_layer charge lower q t)eqn:A; [|discriminate W];
match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;
injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yao in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;
destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 9 p=0%Z \/ (r=None/\ (award 9 p<=snd(fst(flows 9 a5 p))-9)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)9);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Yli]in W;
try solve[injection W as<-;assert(award 9 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];
try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];
pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;
try solve[injection W as<-;cash].
all:repeat match goal with
| |- context[if ?test then _ else _] =>destruct test
|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|]
| |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)
end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;
try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>
destruct(lower h u)as[more|]eqn:B; [|discriminate W];
pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;
injection W as<-;cash.
- rename V into V2. unfold Yih in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;
try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>
destruct(lower q u)as[more|]eqn:B; [|discriminate W];
pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:
valid p=true ->code s=env defs ->source_work charge p s=Some k ->
paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(YbL charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QdtM.

Module QdtN.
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
Import Qa3e QN Qat Qg1 Qa4 QaE.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QdtA Qdss.
Lemma allowance_ok:List.forallb(ok 9 a5)(functions shadow)=true/\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb(ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End QdtN.

Module QdtO.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qa3h Qqo QaE Qat QG Qaj QN Q09 Qa4u Qnh.
Open Scope N_scope.
Import ZArith.
Import QcIY Qij Qlh QcJ6 QcJ7 QcJ8.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QcJ9 Qdss QdtB QdtC QdtI QdtK QdtA QdtM QdtN.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+15)/9.
Lemma dominates p:bare p<=YI p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:
YajH input out budget ->Yhuv input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(YaN YI entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(QdtM.priced_work_clock _ unmarked_ok YI dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold QdtM.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[QdtL.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
Theorem Ylp6 input out events budget:
sourceBehaviour input=Terminate out events ->
YajH input out budget ->shadow_run input out events(budget_ticks budget).
Proof.
intros src bounded;destruct(Ya1n _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(YaN YI entry_call(panSem.set_clock k s))as[n W].
pose proof(bounded _ _ _ _ _ _ S D E O W)as Price.
rewrite guest_ast_structs_empty in S;injection S as<-.
rewrite<-source_declarations_evaluation in D.
assert(M:panSem.code(panSem.set_clock k s)=orig_table)by exact(evaluate_decls_functions _ _ s D).
assert(ok:r<>Some panSem.TimeOut)by(intros ->;exact O).
destruct(marked_runs 0%nat entry_call(panSem.set_clock k s)ltac:(lia)r t(400*k)0 eq_refl M E ltac:(intros ->;exact O)ok ltac:(change(400*k+0+0<=400*k);lia))as(l&_&R&G).
rewrite W in G.
set(u:=panSem.set_code shadow_table s).
change(panSem.evaluate(entry_call,panSem.set_clock(400*k)u)=(r,painted t l))in R.
change(source_work bare entry_call(panSem.set_clock(400*k)u)=Some n)in G.
pose proof(QdtM.priced_work_clock _(proj1 allowance_ok)bare(fun _=>N.le_refl _)entry_call(panSem.set_clock(400*k)u)n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold QdtM.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[QdtL.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock]in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock(400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _(b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t(b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End QdtO.

Module QdtP.
 
Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.


Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.

Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G Qa4H QG QfG Qaj.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa4I Qa4J QcIY.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qdss QdtJ QdtK Qdt7.
Lemma Ylp7:Qdss.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl Qdss.down). Qed.
Lemma Ylp8:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qdss.down early.
Theorem Ylp9 input mem out events cap:
(forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->
shadow_run input out events cap ->
exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],
crepSem.set_clock(SUC cap) (Ylox input mem))=(res,u) /\
Yakj res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price. destruct(local_globals_run input mem FEMPTY out events cap M price)
as(ctx&st&r&final&C&D&E&O&obs).
destruct(Yakl(SUC cap) (Yakd input mem FEMPTY)
(Ylox input mem)later(strlit "main")ctx st r final out)
as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold Ylox;cbn[code set_code];rewrite Ylp7;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact Ylp8.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End QdtP.

Module QdtQ.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->blocks s<=31457280)->Yb2 root start Yin b ->
let g:=fst Yamp in let c:=YI(While g Yin)in
Yb2 root start(While g Yin) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yin(fun st k=>mapped st/\ reached root start(While g Yin)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yin(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEd Yin eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YliI(dec_clock st)u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma YlpA {F}(s:state 64 F):Y8 s ->blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,Ysq;rewrite Ph;cbn[ValWord].
rewrite(proj2(N.leb_le(w2n h)(w2n Yz))High).
destruct(N.ltb_spec(w2n Yz)(w2n Yz-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n Yz)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End QdtQ.

Module QdtR.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi QdtQ Qdoi Qdoh.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*31457281).
Definition ridge_work(update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(YZ9 update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;lia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->blocks s<=31457280)->Yb2 root start Yin b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yin YZ9 ridge_extra Yams guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->blocks s<=31457280)->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(ridge_extra(340+update))(YZ9 update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(ridge_reflects update digest)].
Qed.
End QdtR.

Module QdtS.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QMl QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau Qde Qcn Qfm Qdoh QdtQ QdtR Qdoi.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP Yi(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[]end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite<-trie_price_checked;
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3) (YaA _ _ sharp_set sharp_root))).
intros input ctxt s0 k((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(Un&P).
intros st At;exact(YlpA _(YliE _ _ 0 M B Un P(N.le_0_l _)At)). Qed.

Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(Yh guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition header_layers:=(strlit "compute_requests_hash",Qdsb.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match Ymv(over header_layers)2(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:Ymv(over header_layers)2(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP Yi(strlit "build_mpt_indexed")=Some(trie_params,(Yh guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(YkXq _ _ _ _ payload_checked).
refine(YNg _ _ _ _ _ _ _ QdLL.requests_decl(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Qdsb.requests_hash_work _). }
refine(YNg _ _ _ _ _ _ _ requests_known(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(YkXn _ _ _ _(YkXt _)requests_checked). }
refine(YNg _ _ _ _ _ _ _ Ykrb(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Ykra _). }
exact(YNg _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End QdtS.

Module QdtT.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP Qds QaIk QaK Qa0.
Lemma YlpB {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(YccQ,s)=(None,t) ->
exists top,Yo t top/\ w2n hp+64<=w2n top/\ w2n top<=w2n Yz.
Proof.
intros M H Cap E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>
destruct(Yccc en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(Ya4 _ _ _ _ Body)as(x&A&Rest).
destruct(Ya4 _ _ _ _ Rest)as(y&B' &Adv).
destruct(Ybj _ _ _ _ A)as(_&Gx).
destruct(Ybj _ _ _ _ B')as(_&Gy).
exists(Yab hp(n2w 64));split;[|auto].
assert(Gu:globals u=globals y).
{ rewrite evaluate_eqn in Adv;cbn[evaluate_body]in Adv.
repeat lazymatch type of Adv with context[match ?e with _=>_ end]=>destruct e eqn:?;try discriminate Adv end;injection Adv as<-;reflexivity. }
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64)))).
rewrite Gu,Gy,Gx;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 64)))).
rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QdtT.

Module QdtU.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX QaRx QaS4 Qad Qae Qam QaD QaP Qds QaIk QaK Qa0 QdtT QaRv QbW QaE Qat QbS QdNv.
Definition wd_env f:=if bool_decide(f=strlit "encode_withdrawal_rlp")then Some QdNv.withdrawal_cost else None.
Definition row_fee:=Eval vm_compute in match YdJ wd_env YccQ with Some n=>n|None=>0 end.
Lemma YlpC F:@Ycm F YI YccQ row_fee.
Proof.
refine(Ye6 wd_env _ _ _ _).
- intros f args p sh n D;unfold wd_env;destruct(bool_decide _)eqn:B;[|intros Bad;discriminate Bad].
apply bool_decide_spec in B;subst f;intros[= <-];rewrite Ykrb in D;injection D as _<- _;exact(Ykra F).
- vm_compute;reflexivity.
Qed.
Definition wd_extra:=(YI YccM+row_fee)*(1+251658240/64).
Theorem wd_loop_price {F}(s t:state 64 F)hp r k:
mapped s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=2952790016 ->
evaluate(YccM,s)=(r,t) ->r<>Some TimeOut ->
source_work YI YccM s=Some k ->k<=YI YccM+wd_extra.
Proof.
intros M H Low Cap E Nt W.
set(rank:=fun w:word 64=>1+(2952790016-w2n w)/64).
set(inv:=fun(p:state 64 F)n=>mapped p/\ exists h,Yo p h/\ w2n h<=2952790016/\ n=rank h).
eapply N.le_trans.
- refine(Ynt YI(Yc7j "nwd")YccQ inv row_fee _(rank hp)s r t(conj M(ex_intro _ hp(conj H(conj Cap eq_refl))))E Nt k W).
intros p n v out mid(Map&h&Ph&Lim& ->)Guard Nz Cl Body GoodBody;split.
+exact(fun j=>YlpC F(dec_clock p)out mid j Map Body GoodBody).
+pose proof(YfQ YccQ eq_refl _ _ _ Body)as Exit.
destruct out as[o|];[destruct o;try contradiction;unfold rank;lia|].
destruct(YlpB(dec_clock p)mid h Map Ph Lim Body)as(top&Pt&More&Cap').
exists(rank top);split.
*change(w2n top<=2952790016)in Cap';unfold rank;lia.
*exact(conj(YQ _ _ _ _ Body Map) (ex_intro _ top(conj Pt(conj Cap' eq_refl)))).
- unfold wd_extra;apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
Print row_fee.
End QdtU.

Module QdtV.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaRv QgX.
Definition YlpD(p:prog 64):=match p with While _(DecCall _ _ f _ _)=>bool_decide(f=strlit "encode_withdrawal_rlp")|_=>false end.
Theorem YlpE {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YccM u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR YlpD start u YccM lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QdtV.

Module QdtW.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB QMl QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau Qde Qcn Qfm Qdoh QdtQ QdtR Qdoi QdtS QdtU QdtV QaRv.
Definition YlpF(_:exp 64) (_:prog 64):=Some wd_extra.
Definition payload_price:=Eval vm_compute in match normal_quote_using YlpF(over header_layers) (Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:normal_quote_using YlpF(over header_layers) (Yh guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_env:Y2C header_layers.
Proof.
refine(YNg _ _ _ _ _ _ _ QdLL.requests_decl(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Qdsb.requests_hash_work _). }
refine(YNg _ _ _ _ _ _ _ requests_known(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(YkXn _ _ _ _(YkXt _)requests_checked). }
refine(YNg _ _ _ _ _ _ _ Ykrb(YbZ _ _ _ Yhr)).
2:{ intros input ctxt s0 k _;apply Yfi;exact(Ykra _). }
exact(YNg _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.



Theorem wd_header_phase:phase_ok Header payload_price.
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)payload_env)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(Un&P).
refine(YWx _ _ _ _ Env _ _ _ payload_checked).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(YlpE _ st 0 M B Un P(N.le_0_l _)At)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.


Print payload_price.
End QdtW.

Module QdtX.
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
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a QEA Qdsb QK9 QkL QmM QdZy.
Definition request_map:=sharp_table|+ (strlit "sha256",sha_price).
Definition five:renv:=[(strlit "n",(0,5))].
Definition req_body:=Yh guestFn_compute_requests_hash.
Definition req_cost:=QdZy.all_price trial_text(request_map,[])100 req_body five.
Definition req_limit:=Eval vm_compute in match req_cost with Some o=>rc o|None=>0 end.
Print req_limit.
Lemma request_map_sound F:@Yds F(YaX request_map).
Proof.
apply YIE;[exact(YkVD F)|].
intros ps p sh D;cbn[fst snd]in D|-*;rewrite Qdsb.sha_decl in D;injection D as _<- _;exact(sha_work F).
Qed.
Theorem YlpG {F}(s:state 64 F):mapped s ->knows s five ->forall r t k,evaluate(req_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI req_body s=Some k ->k<=req_limit.
Proof.
intros M K r t k E Nt W.
assert(Q:match req_cost with Some o=>rc o=?req_limit|None=>false end=true)by(vm_compute;reflexivity).
unfold req_cost,all_price in Q;cbn[fst snd]in Q.
destruct(cost _ _ _ _ _)as[o|]eqn:H;[|discriminate Q].
apply N.eqb_eq in Q;rewrite<-Q.
exact(proj1(cost_sound _ _ _ _ s _ o(known_ok F request_map[] (request_map_sound F) (List.Forall_nil _))
(QdZy.all_loops_ok F trial_text 100 request_map[] (trial_text_ok F) (request_map_sound F) (List.Forall_nil _))M K H r t k E Nt W)).
Qed.
End QdtX.

Module QdtY.
Import alist.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.


Import QVf QQD Qbx Qbl Qax.

Import Qcq8 Qka QgW QaSc QdtX QaSb.
Definition hash_entry(p:prog 64):=match p with
|DecCall _ _ f _(DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(k=strlit "cat")
|_=>false end.
Definition outside_hash f:=YccG f&&negb(bool_decide(f=strlit "compute_requests_hash" \/f=strlit "execute_block")).
Definition YlpH(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")
|_=>false end.
Example hash_marked:hash_entry req_body=true.
Proof. reflexivity. Qed.
Lemma no_hash:forallb(YaG hash_entry outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlpI:prog 64:=Eval vm_compute in
match enclosing_on_spine YlpH hash_entry outside_hash(Yh guestFn_payload_header)with
|Some q=>q|None=>Skip end.
Lemma YlpJ:
enclosing_on_spine YlpH hash_entry outside_hash(Yh guestFn_payload_header)=Some YlpI.
Proof. vm_compute;reflexivity. Qed.
Definition req_args:list(exp 64):=match YlpI with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YlpK:YlpI=DecCall(strlit "reqs")(Comb[One;One])(strlit "encode_execution_requests")req_args after_request_encoding.
Proof. reflexivity. Qed.
End QdtY.

Module QdtZ.
Import alist.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.


Import QVf QQD Qbx Qbl Qax.

Import Qcq8 Qka QgW QaSc QdtX QaSb QdtY QkL QaYp.
Definition YlpL:=match req_body with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YlpM {F}(s en:state 64 F):
code s=Yi ->reached req_body s req_body en ->s=en.
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(Yfb _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site hash_entry outside_hash q=true).
{ change(child_run(DecCall(strlit "mark")One(strlit "heap_mark")[]YlpL)s q u)in Edge.
inversion Edge;subst.
- eapply(Yeq _ _ no_hash);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaT _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
Definition after_hash:=match after_request_encoding with Seq _ q=>q|_=>Skip end.
Lemma hash_seq:after_request_encoding=Seq(Call(Some(None,None))(strlit "compute_requests_hash")header_request_args)after_hash.
Proof. reflexivity. Qed.
Lemma YlpN {F}(s en:state 64 F):
code s=Yi ->reached after_request_encoding s req_body en ->
exists ls rt,QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt/\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite hash_seq in At.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Yfb _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Rest)as[(Eq&_)|(p&v&Step&Tail)];[discriminate Eq|].
pose proof(Yfb _ _ _ _ Cu Step)as Cv.
inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YlpM;assumption].
- pose proof(YaT _ _ no_hash after_hash _ _ _ Cu ltac:(vm_compute;reflexivity)Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
Qed.
End QdtZ.

Module Qdta.
Import alist.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN Qab QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.


Import QVf QQD Qbx Qbl Qax.

Import Qcq8 Qka QgW QaSc QdtX QaSb QdtY QkL QaYp.
Lemma YlpO {F}(s:state 64 F)hp n ls rt:
code s=Yi ->n<=5 ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord hp;ValWord(n2w n)]) ->
QJ.entry_call s(strlit "compute_requests_hash")header_request_args req_body ls rt ->
knows(set_locals ls(dec_clock s))five.
Proof.
intros C Bound Req(vs&Args&Look&_).
change(OPT_MMAP(eval s)[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Req in Args.
destruct(FLOOKUP(locals s)(strlit "rh"))eqn:Rh;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(req_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
intros x a u;cbn[five rassoc];destruct(QhI.YeO x(strlit "n"))as[->|D];[|discriminate].
intros[= <-]L;change(Some(ValWord(n2w n):panSem.v 64)=Some u)in L;injection L as<-.
change(0<=w2n(n2w n:word 64) /\ w2n(n2w n:word 64)<=5);rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
End Qdta.

Module Qdtb.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaRv QgX QdtY.
Theorem YlpP {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YlpI u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR YlpH start u YlpI lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdtb.

Module Qdtc.
Import alist.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG Q64 QgS QfW Qco Qfh QY QNo Qde QaeJ QaP QmA Qky QjW.
Import alignment.
Import QAV Qa7 QfX QaN Qch Qbr Qbg Qag Qbw QAv QdP Qao Qbq Qbu QbX Qko Qbv Qam Qe0 Qi2 QzJ Qdu QdN QLm Qtv Qgx Qbk Qa9 QeL QaT Qby QdI Qbc Qaf.
Import QcU QcG Qqh Qcs Qq2 Qcv QbN Qeq QcY ProtectedGlobal QaM Qdx Ql3 Qft QaeK.
Import QEb QT6 QOV Qj2 Qah Qcb Qan QR0 Qiz QaO.

Import QzU Qagc Qcq7 Qcq4 Qcq0.


Import QVf QQD Qbx Qbl Qax.

Import Qcq8 Qka QgW QaSc QdtX QaSb QdtY QkL QaYp QdtZ Qdta Qdtb Qab.
Lemma YlpQ {F}(s en:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
reached YlpI s req_body en ->knows en five.
Proof.
intros M H Cap At;pose proof(proj1 M)as C;rewrite YlpK in At.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(Yfb _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- assert(Ex:excludes_site hash_entry outside_hash q=true).
{ eapply(Yeq _ _ no_hash);[exact C|eassumption|reflexivity]. }
pose proof(YaT _ _ no_hash _ _ _ _ Cu Ex Rest)as Bad.
rewrite hash_marked in Bad;discriminate.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
match goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?t) |- _=>
destruct(YceE st t hp v M H Cap E)as(n&top&Bound& -> &_)end.
destruct(YlpN _ _ Cu Rest)as(ls' &rt' &Call& ->).
eapply YlpO;[exact Cu|exact Bound| |exact Call].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdtc.

Module Qdtd.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae QeM QeO QJm Qh9 QAC QPW Qagv QafG QahO QahQ.
Theorem live_inputs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall s,reached QG.entry_call start ridge s->YdZp start s).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr YkOC)).
intros input ctxt s0 k(D&Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout).
unfold start_setup in D;set(start:=set_clock k s0)in*.

assert(Roots:YdZv start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0i input ctxt s0 k D Roots Next)as Records.
destruct(YhtT input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
exact(YdZq input ctxt s0 k D(YdZt input ctxt s0 k D Sites Entries)).
Qed.
End Qdtd.

Module Qdte.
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
Import Qgv Qaw Qhq Qav QcK Qa7Q QiZ QdI QQ Qfw Qa7R QfR QaG Qo9 QiS Q7v Qae QKJ.
Import alist.
Import Qk7 Qa7S Qa7T QZ Qo9 Qaw QaD QGk QJ QU Qdl QaP QbL Qa0 QE2 Qnb Qag QcD QY Qip Qa7V Qa7W Qfu QHv Qaf Qh1 Qk9 Qei QbW QnN QnC Qli Qa6E QQ Qat Qc2 QlY Qhm Qe5 QaK QaE QiQ QaDf QaDe Qlo QaDd QaJE QaJC QhL QGz Qc9 Qc7 QaJG QaJz Qnj Qi0 QcV QbS Qa6S QAQ QbK QkJ Qvl Qj9 QG QaF9 Qa7z Qa6R QaFl QaG4 Qa7q QaJF QaDg QIj Qab QaK0 QaK6 QeM QeO Qoq Qlh QdLb QdLZ QdLd QEA QdLi QdLj QmB QaeX QEM QkL Qqt Qau Qaj Qfm.
Open Scope N_scope.
Import QFB QdTh.

Definition YlpR:N:=Eval vm_compute in match Ymv(over[])2(Yh guestFn_mpt_nibble_key)with Some k=>k|None=>0 end.
Print YlpR.
Theorem YlpS:YjF(Yh guestFn_mpt_nibble_key)YlpR.
Proof. refine(YkXq _ _ _ YkXp _);vm_compute;reflexivity. Qed.
End Qdte.

Module Qdtf.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae Qhm QdY Qdl QahO QPa QaTT Qav.
Definition left {F}(s:state 64 F):=Ya0G s(strlit "n")-Ya0G s(strlit "i").
Definition balance {F}(s:state 64 F):=N.min 10485760(N.min(blocks s) (left s)).
Lemma YlpT {F} (start s u:state 64 F)v:
mapped s ->Y8 s ->YdZp start s ->
eval s(fst Yamp)=Some(ValWord v)->v<>n2w 0 ->
evaluate(Yin,dec_clock s)=(None,u)->balance u<balance s.
Proof.
intros M A(h&arr&n&H&Tree&Arr&Nn&Small&Space&_)G Nz B.
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yamr(dec_clock s)u M B)as(w&Ad&Inside).
unfold Yamq in Ad;rewrite(Yus(dec_clock s)_ _ _ _ 16 Arr I)in Ad;injection Ad as<-.
destruct A as(hp&fp&sp& (Ph&_) &_&High&_).
destruct Tree as(p&root&live&kinds& (out&dst&sec&Hp&_&_&Room&_) &_).
rewrite Ph in Hp;injection Hp as<-.
change(w2n hp<=2952790016)in High.
assert(Addr:2701131776<=w2n arr+w2n i*16).
{ destruct Inside as(L&_);change(2701131776<=w2n(Ygp arr i 16))in L.
unfold Ygp in L;rewrite<-(n2w_w2n arr),<-(n2w_w2n i),word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in L by(change(dimword 64)with 18446744073709551616;lia);exact L. }
assert(Width:blocks s=(2952790016-w2n hp+7)/8).
{ unfold blocks,lift,Ysq;rewrite Ph;cbn[ValWord];change(w2n Yz)with 2952790016.
rewrite(proj2(N.leb_le _ _)High);destruct(N.ltb_spec 2952790016(2952790016-w2n hp));[lia|rewrite N.add_0_r;reflexivity]. }
pose proof(YhS(strlit "n")Yin 0 eq_refl(dec_clock s)_ Nn)as Fixed.
pose proof(YhS(strlit "i")Yin 1 eq_refl(dec_clock s)i I)as Step.
rewrite B,(proj1 WORD_ADD_0)in Fixed;rewrite B in Step.
assert(L:left s=n-w2n i/\ left u=n-(w2n i+1)).
{ unfold left;rewrite(Ya0I _ _ _ Nn),(Ya0I _ _ _ I),(Ya0I _ _ _ Fixed),(Ya0I _ _ _ Step).
replace(i+n2w 1)%w with(n2w(w2n i+1):word 64)by(rewrite<-word_add_n2w,n2w_w2n;reflexivity);repeat rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);split;reflexivity. }
pose proof(YliI(dec_clock s)u M B)as Drop;change(blocks u<blocks s)in Drop.
unfold balance;lia.
Qed.
End Qdtf.

Module Qdtg.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae Qdtf QahO Qav.
Theorem ridge_budget {F} root(start:state 64 F)b:(forall s,reached root start ridge s->Y8 s/\YdZp start s)->Yb2 root start Yin b ->
let g:=fst Yamp in let c:=YI(While g Yin)in
Yb2 root start(While g Yin) (c+(c+b)*(1+10485760)).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=c+(c+b)*rank s).
{ eapply(Ynt YI g Yin(fun st k=>mapped st/\ reached root start(While g Yin)st/\ k=rank st)b);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yin(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
split;[intros j;exact(Price(dec_clock st)res u j Row Map B nt)|].
destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia].
- exfalso;exact(YEd Yin eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;destruct(Limit st At)as[Arena Live];exact(YlpT start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End Qdtg.

Module Qdth.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi Qdtg QahO Qav Qdoi Qdoh.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row(g:exp 64)(body:prog 64):=Some((YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest:N):=(127+4*(1+limit))+(1+limit)*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using(ridge_extra(340+update))(YZ9 update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b:
(forall s,reached root start ridge s->Y8 s/\YdZp start s)->Yb2 root start Yin b ->
reached_loops root start(ridge_extra b)(Yh guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque Yin YZ9 ridge_extra Yams guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest:
(forall s,reached root start ridge s->Y8 s/\YdZp start s)->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(ridge_extra(340+update))(YZ9 update digest)Env);
[apply ridge_loop;[exact Lim|];exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(ridge_reflects update digest)].
Qed.


End VariableRoom.
End Qdth.

Module Qdti.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QaQp QaK5 QaK3 QaFr QaK1 QaFt QdLV QdLW QdLX.
Import SourceSemantics.
Import QbL Qit Qhm QaFq.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdLY.
 
Definition YlpU:N:=31457280.
Definition YlpV(w:word 64):=w2n w<2952790016.
Lemma YlpW(w:word 64)i:
w=(n2w 2701131776+n2w i*n2w 8)%w ->i<3888119741 ->YlpV w ->i<YlpU.
Proof.
intros E B. unfold YlpV,YlpU.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change((2701131776+i*8)mod 18446744073709551616<2952790016 ->i<31457280).
rewrite N.mod_small by lia;lia.
Qed.
Global Opaque YlpU.
Definition triple_limit:= (YlpU+6)/3+1.
Definition cells_plus:=List.map YkVQ(List.seq 0(N.to_nat(YlpU+6))).
Lemma cells_size:(List.length cells_plus<3*N.to_nat triple_limit)%nat.
Proof.
unfold cells_plus;rewrite List.length_map,List.length_seq.
unfold triple_limit;lia.
Qed.

Lemma node_triple_listed w:ordinaryDomain w ->YlpV w ->
List.In w cells_plus/\List.In(w+n2w 24)%w cells_plus/\List.In(w+n2w 48)%w cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlpW w i E B Low)as Hb;clear B Low.
assert(In:forall j,j<YlpU+6 ->List.In(n2w 2701131776+n2w j*n2w 8)%w cells_plus).
{ intros j Hj;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat j);split.
- unfold YkVQ;rewrite N2Nat.id;reflexivity.
- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;exact Hj]. }
subst w;split;[apply In;lia|].
split.
{ specialize(In(i+3)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+24=2701131776+(i+3)*8)by lia;rewrite C;exact In. }
specialize(In(i+6)ltac:(lia));rewrite !word_mul_n2w,!word_add_n2w in In.
rewrite !word_mul_n2w,!word_add_n2w.
assert(C:2701131776+i*8+48=2701131776+(i+6)*8)by lia.
rewrite C. exact In.
Qed.
Lemma not_tag w:ordinaryDomain w ->w<>n2w 2.
Proof. intros H E;destruct(YB5 w H)as[L _];change(2701131776<=w2n w)in L;rewrite E in L;change(2701131776<=2)in L;lia. Qed.
Definition four_limit:= (YlpU+6)/4+1.
Lemma four_size:(List.length cells_plus<4*N.to_nat four_limit)%nat.
Proof. unfold cells_plus;rewrite List.length_map,List.length_seq;unfold four_limit;lia. Qed.
Definition advance(w:word 64):word 64:=(w+n2w 8)%w.
Lemma advanced_listed w:ordinaryDomain w ->YlpV w ->
forall j,(j<4)%nat ->List.In(Nat.iter j advance w)cells_plus.
Proof.
intros H Low;unfold ordinaryDomain in H;apply pan_globalsProof.in_addresses in H as[i[E B]].
change(i<3888119741)in B;change(w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
pose proof(YlpW w i E B Low)as Hb;clear B Low.
intros j J;subst w;unfold cells_plus;apply List.in_map_iff;exists(N.to_nat(i+N.of_nat j));split.
- unfold YkVQ;rewrite N2Nat.id.
destruct j as[|[|[|[|j]]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];rewrite !word_mul_n2w,!word_add_n2w;apply f_equal;try lia.

- apply List.in_seq;split;[apply Nat.le_0_l|cbn[Nat.add];apply Nat.compare_lt_iff;rewrite<-N2Nat.inj_compare;apply N.compare_lt_iff;lia].
Qed.
Lemma advance_cache(w:word 64)j:(S j<4)%nat ->Ybu1 w(advance(Nat.iter j advance w)).
Proof.
intro J;destruct j as[|[|[|j]]];try lia;cbv beta iota zeta delta[Nat.iter Nat.recursion nat_rect advance];try rewrite<-WORD_ADD_ASSOC,word_add_n2w;try rewrite<-WORD_ADD_ASSOC,word_add_n2w;
first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Global Opaque cells_plus.
End Qdti.

Module Qdtj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QaQp QaK5 QaK3 QaFr QaK1 QaFt QdLV QdLW QdLX.
Import SourceSemantics.
Import QbL Qit Qhm QaFq.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdLY QdoY Qdti Qdoa.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top:N).
Local Abbreviation walking:=(QdLY.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlpV(YcCE u "node").
Theorem triple_rounds f m r t:rounds YeY Yea walking f m r t ->r<>Some TimeOut ->
Yqg(f 0%nat)"level"<=top ->N.of_nat m<=(top+1)*(triple_limit+four_limit+3).
Proof.
intros Rounds NT Top.
assert(Facts:forall i,(i<m)%nat ->Y3T entry(f i) /\evaluate(Yea,dec_clock(f i))=(None,f(S i)) /\Y3T entry(f(S i))).
{ intros i Hi;destruct Rounds as[All Next];destruct(Next i Hi)as(_&res&Run&Rep).
rewrite(YkVZ _ _ _ Run Rep)in Run.
split;[exact(proj1(proj1(All i ltac:(lia))))|split;[exact Run|exact(proj1(proj1(All(S i)ltac:(lia))))]]. }
set(extra_cells:=N.to_nat four_limit).
set(cells:=N.to_nat triple_limit).
set(level:=fun i=>N.to_nat(Yqg(f i)"level")).
assert(Keep:forall i,(i<m)%nat ->Yqg(f(S i))"level"<Yqg(f i)"level" \/
(Yqg(f(S i))"level"=Yqg(f i)"level" /\FLOOKUP(locals(f(S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level") /\
exists node,Ya(f i)(strlit "node")node/\Ya(f(S i))(strlit "slot")(node+n2w 48)%w)).
{ intros i Hi;destruct(Facts i Hi)as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&L&N' &S' &_&_&_&_&_& [Fall|[Lv Sl]]);[left;exact Fall|right].
assert(Eq:FLOOKUP(locals(f(Datatypes.S i)))(strlit "level")=FLOOKUP(locals(f i))(strlit "level"))by(unfold Ya in*;congruence).
split;[apply remaining_frame;[exact(Ybk(strlit "klen")Yea eq_refl _ _ _ E I)|exact Eq]|split;[exact Eq|]].
exists node;split;[exact N|subst slot';exact S']. }
assert(Bound:(m<=(N.to_nat top+1)*(cells+extra_cells+3))%nat).
{ apply(YkVJ level(cells+extra_cells+3) (N.to_nat top)0 m).
- intros i Hi;cbn[Nat.add];unfold level;destruct(Keep i Hi)as[Less|(Same&_)];lia.
- unfold level;lia.
- intros b _ Hb;cbn[Nat.add]in Hb.
destruct(Nat.lt_ge_cases(level(b+(cells+extra_cells+3))%nat)(level b))as[Good|Bad];[exact Good|exfalso].
assert(Mono:forall i d,(i+d<=m)%nat ->(level(i+d)%nat<=level i)%nat).
{ intros i d;induction d as[|d IH];intro H;[rewrite Nat.add_0_r;reflexivity|].
specialize(IH ltac:(lia));replace(i+Datatypes.S d)%nat with(Datatypes.S(i+d))by lia.
unfold level in*;destruct(Keep(i+d)%nat ltac:(lia))as[Less|(Same&_)];lia. }
assert(Flat:forall i,(i<cells+extra_cells+3)%nat ->Yqg(f(Datatypes.S(b+i)))"level"=Yqg(f(b+i)%nat)"level").
{ intros i Hi;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(Same&_)];[exfalso|exact Same].
pose proof(Mono b i ltac:(lia))as A;pose proof(Mono(Datatypes.S(b+i))(cells+extra_cells+3-Datatypes.S i)%nat ltac:(lia))as B.
replace(Datatypes.S(b+i)+(cells+extra_cells+3-Datatypes.S i))%nat with(b+(cells+extra_cells+3))%nat in B by lia.
unfold level in*;lia. }
assert(Zero:forall i,(i<cells+extra_cells+3)%nat ->FLOOKUP(locals(f(Datatypes.S(b+i))))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
exists node,Ya(f(b+i)%nat)(strlit "node")node/\Ya(f(Datatypes.S(b+i)))(strlit "slot")(node+n2w 48)%w).
{ intros i Hi;pose proof(Flat i Hi)as Eq;destruct(Keep(b+i)%nat ltac:(lia))as[Less|(_&Rest)];[lia|exact Rest]. }
set(x:=fun i=>YcCE(f i)"node");set(sl:=fun i=>YcCE(f i)"slot").
assert(Dom:forall i,(i<cells+extra_cells+3)%nat ->ordinaryDomain(x(b+i)%nat)).
{ intros i Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&_&_&_&_&D&_).
unfold x;rewrite(YJb _ _ _ N);exact D. }
assert(SmallNode:forall i,(i<cells+extra_cells+3)%nat ->YlpV(x(b+i)%nat)).
{ intros i Hi;apply CursorLow;exact(proj1(proj1 Rounds(b+i)%nat ltac:(lia))). }
assert(Cell:forall i,(i<cells+extra_cells+3)%nat ->sl(Datatypes.S(b+i))=(x(b+i)%nat+n2w 48)%w).
{ intros i Hi;destruct(Zero i Hi)as(_&node&N&S);unfold x,sl;rewrite(YJb _ _ _ N),(YJb _ _ _ S);reflexivity. }
assert(Mem:forall i c,(i<cells+extra_cells+3)%nat ->memory(f(Datatypes.S(b+i)))c=
if bool_decide(Ybu7(sl(b+i)%nat)(x(b+i)%nat)c)then panSem.Word(n2w 0)else memory(f(b+i)%nat)c).
{ intros i c Hi;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&Data&_).
unfold x,sl;rewrite(YJb _ _ _ N),(YJb _ _ _ S);exact(Data c). }
destruct(Yli0(panSem.Word(n2w 0:word 64)) (fun w:word 64=>panSem.Word w) (fun w:word 64=>(w+n2w 24)%w) (fun w:word 64=>(w+n2w 48)%w)Ybu1 x sl(fun i=>memory(f i))cells_plus b(cells+extra_cells+2)cells(panSem.Word(n2w 2))advance extra_cells)
as(i&p&P&Le&Xs&Sls&Mems&One).
+intros u v Eq;injection Eq;auto.
+intros i Hi;apply node_triple_listed;[apply Dom|apply SmallNode];lia.
+exact cells_size.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intro u;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
+intro u;right;right;reflexivity.
+intros u v H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi.
destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct R as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level0&Lv).
assert(On:~inactive(strlit "go")(f(Datatypes.S(b+i)))).
{ destruct R' as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate. }
destruct(Yli2(dec_clock(f(b+i)%nat))_ level0 Map Lv E On)as[[Step|[Low(node&Nm&Tag&_)]]_].
*change(Yqg(f(Datatypes.S(b+i)))"level"<Yqg(f(b+i)%nat)"level")in Step;rewrite(Flat i ltac:(lia))in Step;lia.
*change(Ya(f(b+i)%nat)(strlit "node")node)in Nm;unfold x;rewrite(YJb _ _ _ Nm);exact Tag.
+intro Ztag;injection Ztag as Zt;change(2=0)in Zt;discriminate.
+intros i Hi Nil;exact(not_tag _(Dom i ltac:(lia)) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi Nil;exact(proj1(YkVU _(Dom i ltac:(lia))) (f_equal(fun l:panSem.word_lab 64=>match l with panSem.Word w=>w end)Nil)).
+intros i Hi;rewrite Nat.add_succ_r;exact(Cell i ltac:(lia)).
+intros i Hi;rewrite Nat.add_succ_r;destruct(Facts(b+i)%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&N' &S' &_&_&Link&_).
pose proof(Cell i ltac:(lia))as C;pose proof(YkVU _(Dom i ltac:(lia)))as(_&Nz&_).
pose proof(YkVU _(Dom(Datatypes.S i)ltac:(lia)))as(Nx&_);rewrite Nat.add_succ_r in Nx.
unfold x,sl in*;rewrite(YJb _ _ _ N')in*;rewrite(YJb _ _ _ S')in*;apply Link;[rewrite C;exact Nz|exact Nx].
+intros i c Hi C D;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)),(proj2(bool_decide_spec _));[reflexivity|split;[exact C|tauto]].
+intros i c Hi No;rewrite Nat.add_succ_r,(Mem i c ltac:(lia)).
destruct(bool_decide _)eqn:Rep;[|reflexivity];apply bool_decide_spec in Rep as[C D];exfalso;apply No;split;[exact C|].
intros ->;apply D;split;[|reflexivity];intro Z;rewrite Z in C;exact(proj2(proj2(YkVU _(Dom i ltac:(lia))))C).
+intros u v H;unfold advance in H;apply WORD_EQ_ADD_RCANCEL in H;exact H.
+intros i Hi;apply advanced_listed;[apply Dom|apply SmallNode];lia.
+exact advance_cache.
+exact four_size.
+fold cells extra_cells;lia.
+assert(Later:forall q,(i+q<=cells+extra_cells+2)%nat ->
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "level")=FLOOKUP(locals(f(b+i)%nat))(strlit "level") /\
FLOOKUP(locals(f(b+(i+q))%nat))(strlit "result")=FLOOKUP(locals(f(b+i)%nat))(strlit "result") /\
Ybud(f(b+(i+q))%nat)=Ybud(f(b+i)%nat)).
{ induction q as[|q IH];intro Hq;[rewrite Nat.add_0_r;auto|].
destruct(IH ltac:(lia))as(A&B&C);replace(b+(i+Datatypes.S q))%nat with(Datatypes.S(b+(i+q)))by lia.
destruct(Zero(i+q)%nat ltac:(lia))as[Lv _];destruct(Facts(b+(i+q))%nat ltac:(lia))as(R&E&R').
destruct(round_facts entry _ _ R E R')as(node&slot&lv&node' &slot' &N&S&_&_&_&_&_&_&Amb&Res&_).
split;[congruence|split;[|congruence]].
rewrite Res;[exact B|].
pose proof(Cell(i+q-1)%nat ltac:(lia))as Sl;replace(Datatypes.S(b+(i+q-1)))%nat with(b+(i+q))%nat in Sl by lia.
unfold sl in Sl;rewrite(YJb _ _ _ S)in Sl;rewrite Sl.
exact(proj1(proj2(YkVU _(Dom(i+q-1)%nat ltac:(lia))))). }
destruct(Later p ltac:(lia))as(Lv&Res&Amb).
pose proof(proj1(Facts(b+i)%nat ltac:(lia)))as R1;pose proof(proj1(Facts(b+(i+p))%nat ltac:(lia)))as R2.
refine(YkVP YeY Yea walking f m r t(b+i)p Rounds NT P ltac:(lia)_).
replace(b+i+p)%nat with(b+(i+p))%nat by lia.
apply(YcCP entry _ _ R1 R2).
*apply YkVY;intros k K;cbn[YcCN List.map List.In]in K.
destruct R1 as[(_&_&W1&_)_];destruct R2 as[(_&_&W2&_)_].
destruct K as[<-|[<-|[<-|[<-|[]]]]];[| |symmetry;exact Lv|symmetry;exact Res].
-- destruct(W1(strlit "node")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "node")ltac:(cbn;tauto))as(v&V).
unfold x in Xs;rewrite(YJb _ _ _ U),(YJb _ _ _ V)in Xs;unfold Ya in U,V;rewrite U,V,Xs;reflexivity.
-- destruct(W1(strlit "slot")ltac:(cbn;tauto))as(u&U);destruct(W2(strlit "slot")ltac:(cbn;tauto))as(v&V).
unfold sl in Sls;rewrite(YJb _ _ _ U),(YJb _ _ _ V)in Sls;unfold Ya in U,V;rewrite U,V,Sls;reflexivity.
*unfold Ybv9;f_equal;[apply functional_extensionality;exact Mems|symmetry;exact Amb]. }
unfold cells,extra_cells in Bound;lia.
Qed.

End Count.
End Qdtj.

Module Qdtk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaG4 Qa7y Qa7z QG QbW QaQp QaK5 QaK3 QaFr QaK1 QaFt QdLV QdLW QdLX.
Import SourceSemantics.
Import QbL Qit Qhm QaFq.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Import QdLY QdoP QdoS QdoT Qdti Qdtj.
Section Count.
Context {F:Type} (entry:state 64 F) (extra:state 64 F->Prop) (top last cheap:N).
Let loop:=While YeY Yea.
Local Abbreviation walking:=(QdLY.walking entry extra).
Hypothesis CursorLow:forall u,walking u ->YlpV(YcCE u "node").
Hypothesis extra_next:forall s u,walking s ->0<clock s ->evaluate(Yea,dec_clock s)=(None,u) ->Y3T entry u ->extra u.
Hypothesis price_last:forall s res u k,walking s ->0<clock s ->evaluate(Yea,dec_clock s)=(res,u) ->res<>Some TimeOut ->
source_work YI Yea(dec_clock s)=Some k ->k<=last.
Hypothesis price_next:forall s u k,walking s ->0<clock s ->evaluate(Yea,dec_clock s)=(None,u) ->walking u ->
source_work YI Yea(dec_clock s)=Some k ->k<=cheap.

Theorem priced_descent s r t k:walking s ->Yqg s "level"<=top ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
k<=4+(4+last)+(top+1)*(triple_limit+four_limit+3)*(4+268)+top*cheap.
Proof.
intros V Top E NT W.
destruct(Ylht YeY Yea walking last 268(fun z=>Yqg z "level"*cheap))with(s:=s)(r:=r)(t:=t)(k:=k)as(m&f&Zero&Rounds&Cost);try assumption.
- intros a res u A Pos Run Rep;pose proof(YkVZ _ _ _ Run Rep);subst res.
destruct(YkVa entry a u(proj1 A)Run)as[U|Off];[left;split;[exact U|exact(extra_next a u A Pos Run U)]|right;exact Off].
- intros a res u j A Pos Run Rep U J;pose proof(YkVZ _ _ _ Run Rep);subst res;pose proof(price_next a u j A Pos Run U J)as Full.
destruct(proj1 A)as[(Map&Link&Slots&Fr)Flag].
destruct(Slots(strlit "level")ltac:(cbn;tauto))as(level&Lv).
assert(On:~inactive(strlit "go")u).
{ destruct(proj1 U)as(_&Go);unfold inactive,Ya in*;rewrite Go;intro B;injection B as B;vm_compute in B;discriminate B. }
destruct(Ylhs(dec_clock a)u level Map Lv Run On)as[[Step|[Low(node&_&Future&_)]]_].
+change(Yqg u "level"<Yqg a "level")in Step;nia.
+rewrite(billed _ _)in J;injection J as<-.
assert(Eq:Yqg u "level"=Yqg a "level").
{ apply remaining_frame;[exact(Ybk(strlit "klen")Yea eq_refl _ _ _ Run I)|].
unfold Ya in*;rewrite Future,Lv;reflexivity. }
rewrite Eq;lia.
- rewrite<-Zero in Top,Cost;pose proof(triple_rounds entry extra top CursorLow f m r t Rounds NT Top)as M.
change(YI(While YeY Yea))with 4 in Cost;nia.
Qed.
End Count.
End Qdtk.

Module Qdtl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6G Qli QlY QaN QaP QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN.
Import Ast.
Import QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import list.
Import Qa6J Qak Qa6H Qa6K Qa6I Qa0 QfR QZ Qa6L QaK Qjr Qa4 Qbf Qa6M Qp4 Qa6N QQ Qa6P Qa6O Qa6Q Qaf Qk9 Qei Qat QaE.
Import finite_map.
Import QN QT Qli Qh1 QlY Qa6M Qa6R Qdl QU Qc9 Qa0Y QO8 QQ QJ Qat Qh6 QaG QaK Qa0 Qa6I Qa6H Qay QaP QfR Qa6L QaFm QaFn QaFo Qqg Qag QS5 QaD QlM QaFp QaFq QDb Q4Z QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qi0 Qei Qk9 QaE Qa4.
Import FunctionalExtensionality.
Import QaK2 QaK3 QaK4 Qhm Qnj QaDf QaG3 Qa6T QaK1 QaK5 QaG4 Qa7y Qa7z QG QbW QdLY QdLS QdLT QdLR QaQq QaK6 QxH QGz QhL QbS QbL Qc7 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yea.
 
Import Qdtk Qdti.
Definition capped_loop:=4+(4+YkUl)+(64+1)*(triple_limit+four_limit+3)*(4+268)+64*next_row.
Section Insertion.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Hypothesis M0:mapped start.
Hypothesis B0:base_addr start=n2w 2701131776.
Lemma running_guard(s u:state 64 F):Y3T s u ->exists w,eval u YeY=Some(ValWord w) /\w<>n2w 0.
Proof.
intros(_&G);exists(n2w 1);unfold Ya in G;cbn[YeY Yx8 eval];rewrite G;split;[reflexivity|].
intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E.
Qed.
Definition YlpX(s:state 64 F) :=exists I:state 64 F ->Prop,
I s/\ (forall u,I u ->YlpV(YcCE u "node")) /\
forall u v,I u ->reached root start(While YeY Yea)u ->
Ya u(strlit "go") (n2w 1) ->0<clock u ->
evaluate(Yea,dec_clock u)=(None,v) ->Ya v(strlit "go") (n2w 1) ->I v.
Definition init(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))
(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s)).
Theorem capped_loop_work s:YlpX s ->reached root start(While YeY Yea)s ->mapped s ->Y3T s s ->
Qc9.YbL s(While YeY Yea)capped_loop.
Proof.
intros(I&Seed&Under&Next)At M Run r t k E NT W.
set(extra:=fun u=>I u/\reached root start(While YeY Yea)u/\mapped u).
assert(Row:forall u,walking s extra u ->0<clock u ->reached root start Yea(dec_clock u) /\mapped(dec_clock u)).
{ intros u(R&_&A&Mu)Pos;destruct(running_guard s u R)as(w&G&Nz);split;[|exact Mu].
exact(reached_child _ _ _ _ _ _ A(while_body_run YeY Yea u w G Nz ltac:(lia))). }
refine(Qdtk.priced_descent s extra 64 YkUl next_row _ _ _ _ s r t k _ _ E NT W).
- intros u(_&Inv&_);exact(Under u Inv).
- intros a u(R&Inv&A&Ma)Pos Rn U;split;[exact(Next a u Inv A(proj2 R)Pos Rn(proj2 U))|].
destruct(running_guard s a R)as(w&G&Nz);split.
+exact(reached_child _ _ _ _ _ _ A(while_next_run YeY Yea a w None u G Nz ltac:(lia)Rn(or_introl eq_refl))).
+exact(YQ _ _ _ _ Rn(Ma:mapped(dec_clock a))).
- intros a res u j A Pos Rn Ok J;destruct(Row a A Pos)as(Ra&Ma);exact(YkUr start M0 B0 _ _ _ _ Ra Ma Rn Ok J).
- intros a u j A Pos Rn(U&_)J;destruct(Row a A Pos)as(Ra&Ma);refine(next_row_price start M0 B0 _ Ra Ma u j Rn _ J).
intro Off;destruct U as(_&G);unfold inactive,Ya,go_key in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
- split;[exact Run|split;[exact Seed|split;[exact At|exact M]]].
- destruct(YcZk start s M0 B0 At)as[Off|Rest].
+exfalso;destruct Run as(_&G);unfold inactive,Ya in*;rewrite G in Off;injection Off as Off;vm_compute in Off;discriminate Off.
+destruct(YkUA start s(proj1 M0)At)as(len&L&Small).
unfold YMq at 1 in Rest;unfold Yuv in Rest;unfold Ya in L;rewrite L in Rest;cbn[ValWord]in Rest;lia.
Qed.
Lemma declared_step key sh e q s n:reached root start(Dec key sh e q)s ->
(forall v,eval s e=Some v ->reached root start q(set_var key v s) ->Qc9.YbL(set_var key v s)q n) ->
Qc9.YbL s(Dec key sh e q)((1+operand_steps e)+n).
Proof.
intros R Step;apply YaPd;intros v V Sh;apply(Step v V);refine(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V _));symmetry;exact Sh.
Qed.
Theorem broken_loop_work s:reached root start(While YeY Yea)s ->mapped s ->(~exists n,Ya s(strlit "node")n) ->
Qc9.YbL s(While YeY Yea) (8+YkUl).
Proof.
intros At M Bad r t k E NT W.
assert(B:k<=YI(While YeY Yea)+(YI(While YeY Yea)+YkUl)*1).
{ eapply(Ynt YI YeY Yea(fun st j=>st=s/\j=1)YkUl);[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos Rn Ok;split.
- intros h H;refine(YkUr start M0 B0(dec_clock s)_ _ _ _(M:mapped(dec_clock s))Rn Ok H).
exact(reached_child _ _ _ _ _ _ At(while_body_run YeY Yea s x G NZ ltac:(lia))).
- destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvD _ _ Rn)|exact(Bad(YcC3(dec_clock s)u Rn))]. }
change(YI(While YeY Yea))with 4 in B;lia.
Qed.
Definition capped_insertion:=3*2+(1+capped_loop+(1+1)).
Lemma insertion_shape:Yh guestFn__mpt_insert_node=Dec(strlit "result")One(panLang.Const(n2w 0)) (Dec(strlit "slot")One(panLang.Const(n2w 0))
(Dec(strlit "go")One(panLang.Const(n2w 1)) (Seq(While YeY Yea) (panLang.Return(Var Local(strlit "result")))))).
Proof. reflexivity. Qed.
Theorem capped_insert_budget s:YlpX(init s) ->reached root start(Yh guestFn__mpt_insert_node)s ->mapped s ->Qc9.YbL s(Yh guestFn__mpt_insert_node)capped_insertion.
Proof.
intros Seed At M.
destruct(YbGU start s(proj1 M0)At)as(len&K&Level&Bound).
rewrite insertion_shape in At|-*.
change capped_insertion with((1+1)+((1+1)+((1+1)+(1+capped_loop+(1+1))))).
apply(declared_step _ _ _ _ s _ At);intros x X R1;injection X as<-.
apply(declared_step _ _ _ _ _ _ R1);intros y Y R2;injection Y as<-.
apply(declared_step _ _ _ _ _ _ R2);intros z Z R3;injection Z as<-.
lazymatch type of R3 with reached _ _ _ ?st=>set(entry:=st)in*end.
assert(Loop:reached root start(While YeY Yea)entry)by exact(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _)).
intros r t k E NT W;refine(YaIX(While YeY Yea) (Var Local(strlit "result"))entry t r k capped_loop _ E NT W).
destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[node Node]|Bad].
- refine(capped_loop_work entry Seed Loop M _).
assert(Scalars:YbuS YbuR entry).
{ intros key In;cbn[YbuR List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first[exists node;exact Node|exists(n2w 0);exact Level|eexists;reflexivity]. }
assert(Link:Ybu6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
split;[exact(conj M(conj Link(conj Scalars(fun k _=>eq_refl))))|unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros o u h Eo No Ho;refine(N.le_trans _ _ _(broken_loop_work entry Loop M _ o u h Eo No Ho)_);[|unfold capped_loop;lia].
intros(n&N);apply Bad;exists n;unfold Ya in*;unfold entry in N;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
End Insertion.
Definition insertion_literal:=Eval vm_compute in capped_insertion.
Eval vm_compute in(insertion_literal,N.log2 insertion_literal).


Print insertion_literal.
End Qdtl.

Module Qdtm.
Import QaO7 QaTf Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Qa6T Qds Qul QaZ Qfo QYm QaLQ.

Import QaLW QaQi QaQj QaMN QPa QcE QaQr QaQs Qws Q5F QyM QaQv QaQw QaRl QaUM QaUK QaUL QeU QaTk QaSi QfD QaR7.

Import QaUW Qdti Qdtl QaK4.
Theorem YlpY(track:bool) `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)h hdr arr count:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->(Ychd track)start h hdr arr count ->
forall s hp live kinds root slot node key len level ptr size,
Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")node ->
Yd2 s h hp live kinds ->(YmV track)s hdr ->Ychv s live kinds root slot node ->YeX s h hp live kinds key len ->
Ynp s key len level ptr size ->w2n level<=w2n len ->YmE s h live kinds ->YtK h ptr size ->
YmU s arr h count ->w2n arr+16*count<=w2n h ->
w2n hp<=2952790016 ->YlpX start s.
Proof.
intros M B Low Ext initial hp live kinds root0 slot0 node0 key0 len0 level0 ptr0 size0
R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0 Room Hi.
set(Inv:=fun s:state 64 F=>exists root slot node key len level ptr size,
Ya s(strlit "result")root/\Ya s(strlit "slot")slot/\Ya s(strlit "node")node/\
Yd2 s h hp live kinds/\YmV track s hdr/\
Ychv s live kinds root slot node/\YeX s h hp live kinds key len/\
Ynp s key len level ptr size/\w2n level<=w2n len/\YmE s h live kinds/\
YtK h ptr size/\YmU s arr h count).
exists Inv;split.
{ exists root0,slot0,node0,key0,len0,level0,ptr0,size0.
exact(conj R0(conj S0(conj N0(conj P0(conj T0(conj C0(conj K0(conj A0(conj F0(conj D0(conj V0 Desc0))))))))))). }
clear initial root0 slot0 node0 key0 len0 level0 ptr0 size0 R0 S0 N0 P0 T0 C0 K0 A0 F0 D0 V0 Desc0.
split.
{ intros s(root&slot&node&key&len&level&ptr&size&_&_&N&Pool&_&Cursor&_).
rewrite(YJb _ _ _ N). unfold YlpV.
assert(L:node=n2w 0 \/live node)by(destruct Cursor as[(_&L&_)|(_&_&_&Ch)];[right;exact L|exact Ch]).
destruct L as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold Ydl in Size;destruct(kinds node);lia. }
intros s u(root&slot&node&key&len&level&ptr&size&Res&Sl&N&Pool&Table&Cursor&Buf&Keys&Bound&Data&Range&Desc)At Go Pos Row Active.
assert(C:clock s<>0)by lia.
assert(G:eval s YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Yea(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct((Ychw track)start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size arr count M B Ext Site Pool Cursor N Sl Res Buf Keys Bound Low Table Data Range Desc Room Row)
as[(r&Off&R&Pr&Du&Tt)|((pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB) &Du&Vu)].

+unfold Ya in Active;rewrite Off in Active;injection Active as Bad;vm_compute in Bad;discriminate.
+assert(Next:reached QG.entry_call start(While YeY Yea)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(YcZo start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Yea=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybk name Yea Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(PU:=Keep(strlit "vptr")ptr eq_refl V0);assert(SU:=Keep(strlit "vlen")size eq_refl S0).
unfold Ya in PU,V,SU,Size;rewrite V in PU;injection PU as<-;rewrite Size in SU;injection SU as<-.
exists pub,next,child,k,l,lev,v,n.
exact(conj Result(conj Sl0(conj Nd(conj P(conj T(conj(or_intror(conj Vpub(conj Slot(conj Link Ch))))
(conj KeyB(conj(conj K(conj L(conj Lv(conj V Size))))(conj Fit(conj Du(conj Range Vu))))))))))).
Qed.
End Qdtm.

Module Qdtn.
Import Qab QaO7 QaTf Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw Qa3 Qrh QPA Qfu QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Qa6T Qds Qul QaZ Qfo QYm QaLQ.

Import QaLW QaQi QaQj QaMN QPa QcE QaQr QaQs Qws Q5F QyM QaQv QaQw QaRl QaUM QaUK QaUL QeU QaTk QaSi QfD QaR7.

Import QaUW Qdti Qdtl Qdtm QaK4 QdLY QaUC QaUU.
Theorem YlpZ `{pair_check:DescriptorPairCheck} {F}
(start s:state 64 F)h hp live kinds node key len ptr size arr count:
mapped start ->base_addr start=n2w sourceBase ->
Ya s(strlit "node")node ->Yd2 s h hp live kinds ->YgC live node ->
YeX s h hp live kinds key len ->Ynp s key len(n2w 0)ptr size ->
YmE s h live kinds ->YtK h ptr size ->
YmU s arr h count ->w2n arr+16*count<=w2n h ->
w2n hp<=2952790016 ->YlpX start(Qdtl.init s).
Proof.
intros M B Nd Pool Live Buf Keys Data Range Desc Room Hi.
set(entry:=Qdtl.init s).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Qdtl.init,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Ynp entry key len(n2w 0)ptr size)by(unfold entry,Qdtl.init,Ynp,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
assert(Small:YlpV node).
{ destruct Live as[->|L];[vm_compute;reflexivity|].
destruct Pool as(out&dst&sec&_&_&_&_&_&_&_&_& (Size&_) &_).
specialize(Size node L);unfold Ydl in Size;unfold YlpV;destruct(kinds node);lia. }
destruct(classical_dec(node=n2w 0 \/kinds node=leaf_block))as[Stop|Continue].
- exists(fun u=>u=entry);split;[reflexivity|split].
+intros u ->;rewrite(YJb _ _ _ N);exact Small.
+intros u v ->At Go Pos Row On.
assert(G:eval entry YeY=Some(ValWord(n2w 1)))by(cbn[YeY Yx8 eval];rewrite Go;reflexivity).
assert(Site:reached QG.entry_call start Yea(dec_clock entry))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|lia]]).
assert(Active:~inactive(strlit "go")v).
{ intro Off;unfold inactive,Ya in*;rewrite On in Off;injection Off as Bad;vm_compute in Bad;discriminate. }
assert(Nz:node<>n2w 0)by exact(proj1(YkVU _(YkVX _ _ _(path_mapped _ _ _ _ M Site)N Row Active))).
destruct Stop as[Z|Leaf];[contradiction|]. destruct Live as[Z|In];[contradiction|].
assert(Buf0:YeX entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w)by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(YchN start(dec_clock entry)v h hp live kinds node key len(n2w 0)ptr size arr count M B Site N eq_refl Pool In Leaf Nz Buf0 Args Data Range Desc Room Row)as(r&_&_&Off).
contradiction.
- destruct Live as[Z|In];[exfalso;apply Continue;left;exact Z|].
assert(Nz:node<>n2w 0)by tauto.
assert(Kind:kinds node=extension_block \/kinds node=branch_block).
{ destruct Data as(_&_&Edges);specialize(Edges node In);destruct(kinds node);tauto. }
exact(YlpY false start h(n2w 0)arr count M B(N.le_0_l _)
(Ychs false start h(n2w 0)arr count M B)
entry hp live kinds(n2w 0) (n2w 0)node key len(n2w 0)ptr size
eq_refl eq_refl N Pool I(or_introl(conj eq_refl(conj In(conj Nz Kind))))Buf Args(N.le_0_l _)Data Range Desc Room Hi).
Qed.
End Qdtn.

Module Qdto.
Import QaO7 QaTf Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qq3 QBC QeS QaS QdE QMn QOm QUh Q0r Q1b Q0W QUo Q0H Qaw QaL1 QyM QRm Q5F QaLu QaLm QSB Q3g QaLh Q0X QaLj QaLl QaM3 QPa QaL2 Qdt QaM7 QaM8 QaLR QaKK QaKL QaKJ QaKI QaM9 QBJ QVv QRl QaMA QG6 QaB QaKO QaMB QaLP QcX QaMD QaMC QaME Qa6K Qa6J QjO QaMF QaL0 QaMK Qyg QaML Qsc Qws QaMM QaM5 QPA Qfu QMC Qp4 QaM4 QaMN QaLx QaFm Qa6H Qa6I QfR Qli Qk9 Qeg QlM QbL Qag QcD Qa6T Qds Qul QaZ Qfo QYm QaLQ QaMO QcE Qai QaUV QaUW QaUM QaTk QeU QaSi QfD QaUD QaTT Qc7 QaKw QaMQ QaLt QaLo.
Local Opaque guestAst Yi evaluate.
Import Qab Qdtn Qdtl Qav QaE Qat.
Theorem Ylpa `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h node vp vl arr count k:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxX s ->
Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXf s h ->memory s h=Word node ->Y8 s ->
YE9 s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YtK h vp vl ->YmU s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(YxX,s)=(None,t) ->source_work YI YxX s=Some k ->k<=YI YxX+capped_insertion.
Proof.
intros M B At H Old Own Cell Arena Typed P0 L0 Range Descs Room E W.
destruct(Yq6 _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
let p:=eval hnf in YxX in change(source_work YI p s=Some k)in W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YEB _ _ _ _ _ E)),Run in W.
destruct(YaN YI pc(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YEB;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YchQ s h node Own Typed Cell)as(key&len&hp&live&kinds&Pair&Pool& (Data&Live) &Buf).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Ynp entry key len(n2w 0)vp vl)by(unfold entry,Ynp,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Hi:w2n hp<=2952790016).
{ destruct Arena as(hp' &fp&sp& (Hp&_) &_&Hi&_);pose proof Pool as(_&_&_&H0&_);rewrite H0 in Hp;injection Hp as<-;exact Hi. }
pose proof(YlpZ start entry h hp live kinds node key len vp vl arr count M B N Pool Live Buf Keys Data Range Descs Room Hi)as Walk.
pose proof(capped_insert_budget start M B entry Walk Visit(path_mapped _ _ _ _ M Visit)_ _ _ Run ltac:(discriminate)J)as Cost.
change(Some(YI YxX+(j+0))=Some k)in W;rewrite N.add_0_r in W;assert(Eq:YI YxX+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdto.

Module Qdtp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import QN QaB QU QqC QaTf Qan QaKw QaLo Q0c QfD QaTU Qbx QaN QQ QaUZ QafI QaTk Qaf Qrh QJ QaZ QafJ QyM QaTm QaTn QEQ QBC QG QaTz QaTT QaUV QfR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdto Qdtl Qav Qc7 QaE Qat.
Definition Ylpb:=YI YHo+(YI YxX+capped_insertion).
Theorem Ylpc `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len k:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YHo s ->
Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YXf s h ->YE9 s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YtK h ptr len ->len<>n2w 0 ->
YmU s arr h n ->w2n arr+16*n<=w2n h ->Y8 s ->
evaluate(YHo,s)=(None,t) ->source_work YI YHo s=Some k ->k<=Ylpb.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Arena Run W.
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBn YxX,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(YnV _ _ _ _ G)in Run.
rewrite Ybb in W.
let g:=eval hnf in YHo in lazymatch g with If ?guard _ _=>change(work_layer YI(source_work YI) (If guard YBn YxX)s=Some k)in W end.
cbn[work_layer]in W;rewrite G in W;rewrite<-?Ybb in W.
destruct(YaN YI YxX s)as[j J].
pose proof(Ylpa start s t h old ptr len arr n j M B Visit H R Paths Cell Arena Typed P L Range V Room Run J)as Cost.
change(YjB(YI YHo) (source_work YI YxX s)=Some k)in W;rewrite J in W;change(Some(YI YHo+j)=Some k)in W.
assert(Eq:YI YHo+j=k)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdtp.

Module Qdtq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import QN QaB QU QqC QaTf Qan QaKw QaLo Q0c QfD QaTU Qbx QaN QQ QaUZ QafI QaTk Qaf Qrh QJ QaZ QafJ QyM QaTm QaTn QEQ QBC QG QaTz QaTT QaUV QfR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdto Qdtl Qav Qc7 QaE Qat Qdtp.
Definition Ylpd `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YE9 s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YtK h ptr len/\len<>n2w 0) ->
YmU s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists en old before,child_run setter_body s Y1W en/\
eval en YcFN=Some(ValWord old) /\
let row:=set_var(strlit "root")(ValWord old)en in
evaluate(YHo,row)=(None,before) /\
forall j,source_work YI YHo row=Some j ->j<=Ylpb.
Theorem Ylpe `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall st,reached QG.entry_call start YHo st ->Y8 st) ->Ylpd start.
Proof.
intros M B Arena s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcHt _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJm start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgM start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Ygs out<=w2n arr)by(unfold Ygs;apply N.max_lub;lia).
destruct(YcgK start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDe _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFO en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaD p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YXf(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
exists en,old,before;split;[exact Edge|split;[exact Read|split;[exact Step|]]].
intros j J;exact(Ylpc start row before h arr n old ptr len j M B Site HH RR Cell Data' (Ycff row h(YcJl row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size(Arena row Site)Step J).
Qed.
End Qdtq.

Module Qdtr.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Q0c.
Definition insert_mark(p:prog 64):=match p with If _ _(panLang.Call _ f _)=>bool_decide(f=strlit "_mpt_insert_node")|_=>false end.
Theorem Ylpf {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YHo u ->Y8 u.
Proof.
intros M B U P Time Site.
refine(YkR insert_mark start u YHo lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qdtr.

Module Qdts.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import QN QaB QU QqC QaTf Qan QaKw QaLo Q0c QfD QaTU Qbx QaN QQ QaUZ QafI QaTk Qaf Qrh QJ QaZ QafJ QyM QaTm QaTn QEQ QBC QG QaTz QaTT QaUV QfR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qdto Qdtl Qav Qc7 QaE Qat Qdtp Qam Qc2 QT Qdtq QUh Qab.
Definition Ylpg:=Yh guestFn_mpt_nibble_key.
Definition Ylph(a:N):=YI setter_body+(a+(YI Y1W+(1+(Ylpb+32)))).
Lemma Ylpi {F}(en before:state 64 F)old k:
eval en YcFN=Some(ValWord old) ->
let row:=set_var(strlit "root")(ValWord old)en in
evaluate(YHo,row)=(None,before) ->
(forall j,source_work YI YHo row=Some j ->j<=Ylpb) ->
source_work YI Y1W en=Some k ->k<=YI Y1W+(1+(Ylpb+32)).
Proof.
intros Read row Step Price W.
change(source_work YI(Dec(strlit "root")One YcFN(Seq YHo YcHp))en=Some k)in W.
rewrite Ybb in W;cbn[work_layer]in W;rewrite Read in W.
lazymatch type of W with context[bool_decide ?P]=>assert(D:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite D in W end.
change(YjB(YI Y1W)(work_layer YI(source_work YI)(Seq YHo YcHp)row)=Some k)in W.
cbn[work_layer]in W;rewrite Step in W;rewrite<-?Ybb in W.
destruct(YaN YI YHo row)as[j J].
destruct(YaN YI YcHp before)as[b B].
rewrite J,B in W.
assert(Bd:b<=32).
{ let p:=eval hnf in YcHp in change(source_work YI p before=Some b)in B.
rewrite Ybb in B;cbn[work_layer]in B.
lazymatch type of B with context[evaluate(?p,?st)]=>destruct(evaluate(p,st))as[[r|]u]end;
cbn[work_layer YjB Yp7 YAz option_map]in B;injection B as<-;vm_compute;discriminate. }
change(Some(YI Y1W+(1+(j+b)))=Some k)in W.
assert(Eq:YI Y1W+(1+(j+b))=k)by congruence.
rewrite<-Eq;specialize(Price j J);lia.
Qed.
Definition Ylpj `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)(a:N):=forall s t h arr n ptr len ret k,
reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YE9 s h ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YtK h ptr len/\len<>n2w 0) ->
YmU s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
source_work YI setter_body s=Some k ->k<=Ylph a.
Lemma Ylpk `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)a:
mapped start ->Ylpd start ->
Yb2 QG.entry_call start Ylpg a ->Ylpj start a.
Proof.
intros M Bound Nib s t h arr n ptr len ret k At H T P L V Descs Room WS E W.
destruct(Bound s t h arr n ptr len ret At H T P L V Descs Room WS E)as(en&old&before&Edge&Read&Step&Price).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&Entry&Run& ->).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Entry))as Visit.
destruct Entry as(vs&Args&Look&Clock).
let p:=eval hnf in setter_body in change(source_work YI p s=Some k)in W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Ylpg,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)D Look)as ->.
lazymatch type of Run with evaluate(_,?u)=_=>set(y:=u)in*end.
destruct(YaN YI Ylpg y)as[j J].
pose proof(Nib y _ _ j Visit(path_mapped _ _ _ _ M Visit)Run ltac:(discriminate)J)as Cost.
rewrite J in W.
set(mid:=set_var(strlit "nk")val(set_locals(locals s)z))in*.
destruct(YaN YI Y1W mid)as[b B].
pose proof(Ylpi mid before old b Read Step Price B)as BoundB.
destruct(_&&_)%bool in W.
- change(YjB(YI setter_body)(Yp7(Some j)(source_work YI Y1W mid))=Some k)in W.
rewrite B in W;change(Some(YI setter_body+(j+b))=Some k)in W.
assert(Eq:YI setter_body+(j+b)=k)by congruence;rewrite<-Eq;unfold Ylph;lia.
- change(Some(YI setter_body+(j+0))=Some k)in W.
assert(Eq:YI setter_body+(j+0)=k)by congruence;rewrite<-Eq;unfold Ylph;lia.
Qed.
End Qdts.

Module Qdtt.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP QdLA QmO Qt3 QdLE QbS Qa4y QcV QdLF Qb0 Qwc QsO QJ QOq Qyz QmV QtC Qe5 Qgq Qij QeM QeO Qlh Qo8 Qoq QdLL QEA QFB Qdoe QdNv QdLi Qqt QdLb QFi QEM QkJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Import Qau Qde Qcn Qfm Qdoh QdtQ QdtR Qdoi QdtS QdtU QdtV QaRv QdtW QdtX QdtY Qdtc Qdtb Qab QVf Qka Qaa Qdtd Qdth Qdte Qdtq Qdtr Qdts QaTf.
Definition indexed_fee:=Eval vm_compute in Ylph YlpR.
Print indexed_fee.
Theorem Ylpl:covered_starts(fun _ _ s0 k=>
@Ylpj Ycg7 _(set_clock k s0)YlpR).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)YlpS)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(Un&P).
refine(Ylpk _ _ M(Ylpe _ M B _)Nib).
intros st At;exact(Ylpf _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End Qdtt.

Module Qdtu.
Import QaTf Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QdE QMn QaKp QaKo QDg QFu QaKr QaOW Qgo QaOV QcE Qab Qaj QG QaS Qau QGh QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOd Qdb Qay Qa6S Qam QaOi QaOg QaOU QRm Q5F QaKt Qa0 QbL.
Local Opaque guestAst Yi evaluate.
Import QaPA QaP9 Qai QaOj.

Import QaTe QaTg QaTi QaTU QfD QaTT QeU QaOf QaKn QaTV QaOV Qaez QaUZ.
Local Opaque guestAst.
Import Qdts Qc7 QaE.
Definition row_tail:=match Yin with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,
reached QG.entry_call start Yin row ->Ya row(strlit "m")h ->YE9 row h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoA row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(Yin,row)=(None,t) ->
exists st done_,child_run Yin row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\
forall j,source_work YI indexed_set_call st=Some j ->j<=YI indexed_set_call+Ylph a.
Theorem Ylpm input ctxt s0 k a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@Ylpj Ycg7 _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHi _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya4 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yin row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHG _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVn start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbC _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHc setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkC;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgC row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst&Vst&Gl).
destruct(YcW4 start row Yin M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgA st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVp st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YI p st=Some j)in W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YkC _ _ _ _ Step)),Call in W.
destruct(YaN YI setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(Ycff st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(YjB(YI indexed_set_call)(Yp7(source_work YI setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YI indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YI indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdtu.

Module Qdtv.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qa4 Qat.
Open Scope N_scope.

 
Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price last
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>last end) /\
match r with
|None|Some panSem.Continue=>exists m,m<n/\ inv u m
|_=>0<n end) :
forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=last+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yao in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as[bound next].
destruct(YaN charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- Ybb,J in W.
destruct res as[res|];[destruct res|];cbn[Yli]in W;
try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);
destruct(YaN charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdtv.

Module Qdtw.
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
Import QN QT QU QaD Qaw QQ QaP QaO Qae QaG QZ Qad QvH QJ Qaf Qaa QG QaS QcC Qdj QdM QY Qec QaH QgP Qej Qv6 Qbo QbQ QaQ QLq QaB Qak Qd2 QfV Qub QcF QkH QaW Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qbl QjX QmN QcT Qaj Qau QiY Qcv QfQ QfM Qcq Qb0 Qam Qn1 Qab QaK Qcz QfO Qav QaV Qcn Qde Qfl QdLo QaF5 QgT QbW Qbi QaE Qat Qac Qhq Qai QbH Qi0 Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QDg Qdog Qdoh Qdoi Qdol QeS QbW Qaa QJ Qae Qdtf QahO Qav Qdtv.
Definition Ylpn {F} root(start:state 64 F)b:=forall s u v j,
reached root start ridge s ->mapped s ->Y8 s ->YdZp start s ->
eval s(fst Yamp)=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(Yin,dec_clock s)=(None,u) ->source_work YI Yin(dec_clock s)=Some j ->j<=b.
Theorem ridge_return_budget {F} root(start:state 64 F)b last:Ylpn root start b ->(forall s,reached root start ridge s->Y8 s/\YdZp start s)->Yb2 root start Yin last ->
let g:=fst Yamp in let c:=YI(While g Yin)in
Yb2 root start(While g Yin) (last+c+(c+b)*(1+10485760)).
Proof.
intros Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YI g Yin(fun st k=>mapped st/\ reached root start(While g Yin)st/\ k=rank st)b last);
[|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start Yin(dec_clock st))by
(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YEd Yin eq_refl _ _ B).

- destruct(Limit st At)as[Arena Live];split;[intros j;exact(Cheap st u v j At Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlpT start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End Qdtw.

Module Qdtx.
Import QaTf Qcn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbD QJ QaY Qbx QbE QIJ QHs QCz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa0 QaP QsP Qbf QaD QiQ QQ Qfw QtE QJT QtF QDU QJS Qak.
Import lemmas.
Import QKf Qi0 QFI Qp4 Qqg Qds Qlo Qls Qlv Qh1.
Import Parameters.
Import QK6 Qlo Qck QaT QcP QaM Qi0 Qao QqC QHd Qls Qlv QqY QGh Qjr QLl QLt QLs Qan Qcb QaO QfE Qex Qq3 Qt8 Qo4 Qws QZ QaS QEQ QdE.
Import Parameters.
Import Qrh Qlv Qls QLk QLr Qo4 QLP QtH Qlo Qav QfR QaD QaP QKM QtK QbK Qvt QLQ QIj Qfw QLO QLJ QGk QDb QHp QjG QaG QHv Qfu.

Import QM5 QMC QMW QtE QtF QtK QaY Qzv Qi0 QNe QaK Qck Qax QaT Qat QbD QcP QtH QNt QNl QNu QMi QF3 QMs QFK QNv Qaa Qrh QqC QNT Qt8 Qaw Qq3 QBC QeS QdE QMn QaKp QaKo QDg QFu QaKr QaOW Qgo QaOV QcE Qab Qaj QG QaS Qau QGh QaKi.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QaOd Qdb Qay Qa6S Qam QaOi QaOg QaOU QRm Q5F QaKt Qa0 QbL.
Local Opaque guestAst Yi evaluate.
Import QaPA QaP9 Qai QaOj.

Import QaTe QaTg QaTi QaTU QfD QaTT QeU QaOf QaKn QaTV QaOV Qaez QaUZ.
Local Opaque guestAst.
Import Qdts Qc7 QaE Qdtu Qdtw QaJA QFu Qdoi QahO Qdtf Qab Qdl.
Definition row_fee a:=YI Yin+(Yc9W+(1+((YI indexed_set_call+Ylph a)+10))).
Lemma Ylpo {F} (start:state 64 F)a:
mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->
Ylpn QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start Yin(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcHU start(dec_clock s)Yin M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values
(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(Yl4 _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in Yin in change(source_work YI p(dec_clock s)=Some j)in W.
rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2c,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(YaN YI Y2c y)as[x X];
pose proof(Yc9X y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(YaN YI indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(YjB(YI Yin)(Yp7(Some x)(source_work YI row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(YjB(YI Yin)(Yp7(Some x)(source_work YI p mid))=Some j)in W.
rewrite Ybb in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YI p mid=Some b)in P.
rewrite Step in W;rewrite Ybb in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YI Yin+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YI Yin+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YI Yin+(x+0))=Some j)in W.
assert(Eq:YI Yin+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End Qdtx.

Module Qdty.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.

Import Qei QtC Qe5 Qgq QJ QsO QDg QkJ QzQ QaJA QFu QFi Qdtg QahO Qav Qdoi Qdoh Qdtw.
Section VariableRoom.
Let limit:N:=10485760.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YI(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(YZ9 update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra YjB Yp7 YAz option_map].
f_equal;repeat match goal with|-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
unfold ridge_work;nia.
Qed.

Lemma ridge_loop {F} root(start:state 64 F)b last:
Ylpn root start b ->
(forall s,reached root start ridge s->Y8 s/\YdZp start s)->Yb2 root start Yin last ->
reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last Cheap Lim Row).
Qed.
Local Opaque Yin YZ9 ridge_extra Yams guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:
Ylpn root start cheap ->
(forall s,reached root start ridge s->Y8 s/\YdZp start s)->
Yb2 root start(Yh guestFn_mpt_set)update ->
Yb2 root start(Yh guestFn_mpt_root)digest ->
Yb2 root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros Cheap Lim U R;pose proof(Yc9Y _ _ _ _ U R)as Env.
apply(YWx root start(ridge_extra cheap(340+update))(YZ9 update digest)Env);
[apply ridge_loop;[exact Cheap|exact Lim|];exact(YNN root start _ _ Env Yin _(YSR _) (Yc9b update digest))|exact(ridge_reflects update digest cheap)].
Qed.


End VariableRoom.
End Qdty.

Module Qdtz.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ.

Definition row_loop:=While(fst YFV)(snd YFV).
Definition counted_database_work n:=YI row_loop+(YI row_loop+QdsW.row_price)*N.min n(Yjo 16).
Theorem counted_database_rows {F}(s t:state 64 F)total r k:
mapped s ->Ya s(strlit "n")total ->evaluate(row_loop,s)=(r,t) ->r<>Some panSem.TimeOut ->
source_work YI row_loop s=Some k ->k<=counted_database_work(w2n total).
Proof.
intros M Len E Nt W.
set(rank:=fun st:state 64 F=>w2n total-Yuv w2n st(strlit "i")).
assert(P:k<=YI row_loop+(YI row_loop+QdsW.row_price)*rank s).
{ refine(Ynt YI _ _(fun st j=>mapped st/\Ya st(strlit "n")total/\j=rank st)QdsW.row_price
_ _ s r t(conj M(conj Len eq_refl))E Nt k W).
intros st j v res u(Map&Size& ->)Test NZ Fuel Run Ok;split;[intros h;apply(QdsW.row_work F(dec_clock st)res u h Map Run Ok)|].
destruct(lower_true st(strlit "i")(Var Local(strlit "n"))v Test NZ)as(i&top&Ix&Top&Lt).
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord top))in Top;rewrite Size in Top;injection Top as<-.
pose proof(YhS(strlit "n")(snd YFV)0 eq_refl(dec_clock st)total Size)as Same.
pose proof(YhS(strlit "i")(snd YFV)1 eq_refl(dec_clock st)i Ix)as Step.
rewrite Run,(proj1 WORD_ADD_0)in Same;rewrite Run in Step.
unfold rank;rewrite(Yv9 _ _ _ _ Ix).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(w2n total-w2n(i+n2w 1)%w);split.
- rewrite Yq by(pose proof(w2n_lt total);lia);lia.
- split;[exact(YQ _ _ _ _ Run Map)|];split;[exact Same|rewrite(Yv9 _ _ _ _ Step);reflexivity]. }
pose proof(QdsW.rows_work F s r t k M E Nt W)as Window.
unfold counted_database_work;destruct(N.min_spec(w2n total)(Yjo 16))as[(_& ->)|(_& ->)];[|exact Window].
eapply N.le_trans;[exact P|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank;lia.
Qed.
End Qdtz.

Module Qdu0.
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
Import QT QU QN Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsO Qa4y QTv Qat QbS Qa0B Qa09 QfG QaEi.
Import Parameters SourceSemantics.
Import Qdl Qc2 QQ QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb QbW QaP Qa0 QaE QaEj QZ Qdtz QaHV QaHW QpD QMG Qc9 QGz.
Definition db_result:=panLang.Return(Var Local(strlit "t")):prog 64.
Definition db_iter:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq row_loop db_result).
Definition db_iter_price n:=2+(1+(counted_database_work n+2)).
Definition db_count_price n:=2+(1+(Yc2X+(YI Ya6C+(163065+db_iter_price n)))).
Lemma counted_database_iter {F}(s:state 64 F)total:mapped s ->Ya s(strlit "n")total ->
YbL s db_iter(db_iter_price(w2n total)).
Proof.
intros M N r t k E Nt W;unfold db_iter_price;apply(YqP(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
intros fin0 out0 k0;refine(Yzh row_loop db_result en _ _ _ _ out0 fin0 k0).
- intros o u h;apply(counted_database_rows en u total o h M);apply Yat;[discriminate|exact N].
- intros u Pass;intros o t0 h;apply(@Ye6 F Yc2a Yc2d db_result 2 eq_refl u o t0 h(YQ _ en _ _ Pass M)).
Qed.




Definition returning_price:=Eval vm_compute in db_count_price 1048575.
Print returning_price.
End Qdu0.

Module Qdu1.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt QdLA QdLO QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdMc Qij QeM QeO Qlh Qo8 Qoq QdPD QdPE.


Import Qdu0.


Definition Ylpp:=QEA.sharp_table
|+ (strlit "rlp_put_u256",QdLJ.YkSV)
|+ (strlit "calculate_blob_gas_price",QdPE.blob_price).
Definition recalc:=List.map strlit["encode_header";"header_hash";"calculate_excess_blob_gas";"validate_header"].
Definition enc_table:=List.fold_left YkRa recalc Ylpp.
Eval vm_compute in List.map(YaX enc_table)recalc.
Lemma Ylpq F:@Yds F(YaX enc_table).
Proof.
unfold enc_table;apply YkRe;unfold Ylpp.
eapply YmM;[|exact QdPE.YkwI|exact(QdPD.sharp_blob_price F)].
refine(YmM _ _ _ _ _ _(QEA.YkVD F)_(QdLJ.YkSb F)).
unfold YlI;vm_compute;reflexivity.
Qed.
End Qdu1.

Module Qdu2.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Definition Ylpr:exp 64:=Op Add[Var Local(strlit "txs");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma Ylps {F}(s t:state 64 F)r:mapped s->evaluate(tx_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YloB t Ylpr<YloB s Ylpr.
Proof.
intros M E Active.
destruct(Ya9g tx_row Ylpr false s t r eq_refl E Active)as(v&V).
destruct(Y7y _ _ s _(proj2 M)V)as(w&A&_&H).
refine(YloC s t Ylpr w 16 A _ H ltac:(lia)).
unfold Ylpr in*;cbn[eval extra.OPT_MMAP]in A|-*.
destruct(FLOOKUP(locals s)(strlit "txs"))as[[[p]|fs|nm fs]|]eqn:P;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhS(strlit "txs")tx_row 0 eq_refl s p P)as P'.
pose proof(YhS(strlit "i")tx_row 1 eq_refl s i I)as I'.
rewrite E in P',I';destruct Active as[->| ->];[|contradiction].
unfold Ya in P',I';rewrite P',I'.
injection A as<-.

change(Some(ValWord((p+n2w 0)+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
all:try discriminate A. Show. Qed.
End Qdu2.

Module Qdu3.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Lemma YkbB {F} name sh f op es tail(s t:state 64 F)ret w:
memaddrs s=ordinaryDomain->Ya s(strlit "wd")w->
evaluate(DecCall name sh f[Op op(LoadByte(Var Local(strlit "wd"))::es)]tail,s)=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros M H;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP].
destruct(eval s(Op _ _))as[v|]eqn:V;[|discriminate].
intro E;cbn[eval extra.OPT_MMAP]in V.
destruct(eval s(LoadByte(Var Local(strlit "wd"))))as[x|]eqn:X.
- destruct(Y7y true(Var Local(strlit "wd"))s x M X)as(y&A&_&Y).
change(FLOOKUP(locals s)(strlit "wd")=Some(ValWord y))in A;unfold Ya in H;rewrite H in A;injection A as ->;exact Y.
- cbn[eval]in X;rewrite X in V;discriminate.
Qed.
Lemma Ylpt:FLOOKUP Yi(strlit "withdrawal_rlp_len")=Some([(strlit "wd",One)],(Yh guestFn_withdrawal_rlp_len,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykx6 {F}(s t:state 64 F)pc ls rt w ret:
mapped s->lookup_code(code s)(strlit "withdrawal_rlp_len")[ValWord w]=Some(pc,(ls,rt))->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t)->w2n w<heapEnd.
Proof.
intros(C&M)L E;unfold lookup_code in L;rewrite C,Ylpt in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
unfold Yh in E;cbn[guestFn_withdrawal_rlp_len body]in E.
eapply YkbB;[ | |exact E].
- exact M.
-
reflexivity.
Qed.
End Qdu3.

Module Qdu4.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Import Qdu3 QaD Qbg QfI Qag.
Definition fld:=panLang.Load One(Op Add[Var Local(strlit "pl");Const(n2w 48)]) :exp 64.
Definition Ylpu:=Op Add[fld;Panop Mul[Var Local(strlit "i");Const(n2w 44)]].
Lemma Ylpv {F}(s t:state 64 F)r p:
Ya s(strlit "pl")p->mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->eval t fld=eval s fld.
Proof.
intros P M E Active.
pose proof(Ydk _(YbQ 8)wd_row ltac:(vm_compute;reflexivity)s t _(proj1 M)E)as Data.
pose proof(f_equal fst Data)as Mem;change(memory t=memory s)in Mem.
pose proof(YQ _ _ _ _ E M)as Mt.
unfold fld;cbn[eval extra.OPT_MMAP];unfold mem_load;cbn[mem_load_f];rewrite Mem,(proj2 Mt),(proj2 M).
unfold Ya in P;rewrite P.
pose proof(YhS(strlit "pl")wd_row 0 eq_refl s p P)as P'.
rewrite E in P';destruct Active as[->| ->];[|contradiction].
unfold Ya in P';rewrite P',(proj1 WORD_ADD_0);reflexivity.
Qed.
End Qdu4.

Module Qdu5.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Import Qdu3 Qdu4 QaD Qds.
Lemma Ylpw {F}(s:state 64 F)e v:
eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some v ->
exists p i,eval s e=Some(ValWord p) /\ Ya s(strlit "i")i/\ v=ValWord(Ygp p i 44).
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e)as[[[p]|fs|nm fs]|];
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|xs|nx xs]|]eqn:I;try discriminate.
intro H;change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some v)in H;injection H as<-.
exists p,i;split;[reflexivity|split;[exact I|unfold Ygp;rewrite(proj1 WORD_ADD_0);reflexivity]].
Qed.
Lemma Ylpx {F}(s:state 64 F)e p i:
eval s e=Some(ValWord p)->Ya s(strlit "i")i->
eval s(Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 44)]])=Some(ValWord(Ygp p i 44)).
Proof.
intros P I;unfold Ya in I;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(p+((i*n2w 44)+n2w 0))%w)=Some(ValWord(Ygp p i 44))).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Ylpy {F}(s t:state 64 F)r:mapped s->evaluate(wd_row,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YloB t Ylpu<YloB s Ylpu.
Proof.
intros M E Active;pose proof(YfQ wd_row eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
destruct(Yhk _ _ _ _ _ s t E)as(vs&b&ls&rt&val&z&u&Args&L&Run&_).
change(extra.OPT_MMAP(eval s)[Ylpu]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s Ylpu)as[v|]eqn:A;[injection Args as<-|discriminate].
destruct(Ylpw s fld v A)as(p&i&P&I&->).
pose proof(Ykx6 s z _ _ _ _ _ M L Run)as H.
refine(YloC s t _ _ 44 A _ H ltac:(lia)).
pose proof(YhS(strlit "i")wd_row 1 eq_refl s i I)as I';rewrite E in I'.
assert(Pt:eval t fld=Some(ValWord p)).
{ assert(Pl:exists a,Ya s(strlit "pl")a).
{ unfold fld in P;cbn[eval extra.OPT_MMAP]in P;destruct(FLOOKUP(locals s)(strlit "pl"))as[[[a]|fs|nm fs]|]eqn:X;try discriminate;exists a;exact X. }
destruct Pl as(a&Pa);rewrite(Ylpv s t _ a Pa M E(or_introl eq_refl));exact P. }
pose proof(Ylpx t fld _ _ Pt I')as X;rewrite Ya9h in X;exact X.
Qed.
End Qdu5.

Module Qdu6.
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
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW.
Import Parameters.
Import Qhm QTv QdY.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsd.

Import Qdu2 Qdu5 QcV QbS.

Definition prices:=YaX Qdu1.enc_table.
Definition Ylpz(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition length_price:=Eval vm_compute in match normal_quote_using Ylpz prices(Yh guestFn_block_rlp_length)with Some k=>k|None=>0 end.
Print length_price.
Definition Ylq0:=Eval vm_compute in match YdJ prices tx_row with Some k=>k|None=>0 end.
Definition Ylq1:=Eval vm_compute in match YdJ prices wd_row with Some k=>k|None=>0 end.
Print Ylq0. Print Ylq1.
Lemma Ylq2 F:@Ycm F YI(Yh guestFn_block_rlp_length)length_price.
Proof.
refine(YBe Ylpz prices(Qdu1.Ylpq F)_ _ _ _).
- unfold Yh;cbn[guestFn_block_rlp_length body loop_obligations].
repeat split;intros extra Q;injection Q as<-;intros s r t k M E Nt W.
+eapply N.le_trans.
*refine(YloD _ tx_row _ Ylq0 _ Ylps s r t k M E Nt W).
refine(Ye6 prices(Qdu1.Ylpq F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+eapply N.le_trans.
*refine(YloD _ wd_row _ Ylq1 _ Ylpy s r t k M E Nt W).
refine(Ye6 prices(Qdu1.Ylpq F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
- vm_compute;reflexivity.
Qed.
End Qdu6.
