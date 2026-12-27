From Candidate Require Import ProofBatch0017 ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0119 ProofBatch0162 ProofBatch0001 ProofBatch0008 ProofBatch0018 ProofBatch0042 ProofBatch0010 ProofBatch0011 ProofBatch0012 ProofBatch0009 ProofBatch0015 ProofBatch0016 ProofBatch0014 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0019 ProofBatch0020 ProofBatch0021 ProofBatch0068 ProofBatch0153 ProofBatch0040 ProofBatch0041 ProofBatch0039 ProofBatch0154 ProofBatch0028 ProofBatch0034 ProofBatch0052 ProofBatch0024 ProofBatch0038 ProofBatch0006 ProofBatch0023 ProofBatch0161 ProofBatch0075 ProofBatch0030 ProofBatch0043 ProofBatch0022 ProofBatch0044 ProofBatch0035 ProofBatch0070 ProofBatch0047 ProofBatch0159 ProofBatch0155 ProofBatch0002 ProofBatch0026 ProofBatch0060 ProofBatch0157 ProofBatch0053 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0049 ProofBatch0037 ProofBatch0139 ProofBatch0059 ProofBatch0063 ProofBatch0045 ProofBatch0025 ProofBatch0036 ProofBatch0046 ProofBatch0058 ProofBatch0078 ProofBatch0073 ProofBatch0069 ProofBatch0054 ProofBatch0065 ProofBatch0124 ProofBatch0051 ProofBatch0125 ProofBatch0061 ProofBatch0138 ProofBatch0067 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0133 ProofBatch0129 ProofBatch0079 ProofBatch0126 ProofBatch0106 ProofBatch0146 ProofBatch0111 ProofBatch0118 ProofBatch0081 ProofBatch0095 ProofBatch0027 ProofBatch0066 ProofBatch0057 ProofBatch0089 ProofBatch0084 ProofBatch0093 ProofBatch0097 ProofBatch0120 ProofBatch0080 ProofBatch0062 ProofBatch0056 ProofBatch0102 ProofBatch0055 ProofBatch0091 ProofBatch0131 ProofBatch0132 ProofBatch0103 ProofBatch0088 ProofBatch0074 ProofBatch0076 ProofBatch0071 ProofBatch0104 ProofBatch0094 ProofBatch0112 ProofBatch0087 ProofBatch0147 ProofBatch0150 ProofBatch0152 ProofBatch0160 ProofBatch0151 ProofBatch0083 ProofBatch0077 ProofBatch0082 ProofBatch0086 ProofBatch0096 ProofBatch0105 ProofBatch0113 ProofBatch0072 ProofBatch0090 ProofBatch0092 ProofBatch0122 ProofBatch0123 ProofBatch0029 ProofBatch0099 ProofBatch0100 ProofBatch0121 ProofBatch0128 ProofBatch0130 ProofBatch0127 ProofBatch0098 ProofBatch0107 ProofBatch0149 ProofBatch0064 ProofBatch0050 ProofBatch0141 ProofBatch0142 ProofBatch0116 ProofBatch0144 ProofBatch0134 ProofBatch0085 ProofBatch0156 ProofBatch0158.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem loopSem crepProps loopProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.cakeml.pancake Require panLang pan_simp pan_globals pan_to_crep crepLang pan_to_word pan_common loopLang crep_to_loop crep_arith loop_to_word.
From Stdlib Require ZArith Setoid Lia List.
From InitE.InitE Require SourceDeclarations SourceOrder SourceFacts SourceAllocation SourceSemantics Parameters Challenge NatE Observations SubmissionModel BaselineCompiler MachineConfigCorrect MachineInterference BackendConfigFacts BaselineArtifactLayout.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_rawcall word_to_stack stack_alloc stack_remove stack_names stack_to_lab backend data_to_word bvl_to_bvi labLang lab_filter lab_to_target word_to_word wordConvs word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof stack_rawcallProof stack_namesProof stack_allocProof word_gcFunctions lab_filterProof stack_to_labProof backendProof word_simpProof data_to_word_gcProof word_instProof word_cseProof word_copyProof word_unreachProof word_removeProof wordConvsProof word_allocProof word_to_wordProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof pan_simpProof pan_structsProof pan_to_wordProof pan_to_crepProof pan_to_targetProof crep_to_loopProof loop_to_wordProof loop_liveProof crep_arithProof.
From InitE.Compilation Require FrontendSimplify FrontendStructs FrontendGlobals FrontendCrep WordPipeline CompilerConfig StackAllocation StackRemoval StackNames RawCalls Sections Target Complete ConcreteCertificate Frontend Stack FrontendWords FrontendLoops.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem wordSem stackSem stackProps wordConvs labSem labProps backendProps.
From InitE.Baseline Require Submission Artifacts Metadata SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation NativeEntryResources SourceMemoryInstallation BaselineCertificate.
From Galette.cakeml.semantics.proofs Require semanticsProps evaluateProps.
From Galette.HOL.src.list.src.rich_list Require lastn.
From Galette.cakeml.misc.misc Require fromList2.
From Galette.cakeml.compiler.backend.reg_alloc Require reg_alloc parmove.
From Galette.cakeml.compiler.backend.reg_alloc.parmove Require proofs.
From Galette.cakeml.compiler.backend.semantics.wordProps Require stack_swap stack_max clock dec_clock code consts consts_with permute_swap.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require basic compile_props state_rel gc stack_rel moves inst comp_lemmas syntax comp_correct comp_semantics.
From InitE.Target Require RegisterNameFacts Configuration ReducedTypes.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem ast.
From Galette.HOL.src.relation Require relation.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic bytes inst compile_lemmas rl_syntax rl_invariants rl_nop rl_labels rl_compute rl_remove code_props pos_props shmem cc_setup cc_asm cc_jump cc_ffi cc_install cc_share compile_correct sem_machine init_defs init_state_rel filter_skip semantics_compile.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.

Module Qc50.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QdKw QbTQ QbZV.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=4)%nat.
Proof. unfold reserve;repeat match goal with |-context[if ?b then _ else _]=>destruct b end;lia. Qed.
Lemma while_run n e p (s:state 64 F):
(n<=4)%nat ->
advances n p (dec_clock s) ->
(forall m:state 64 F,clock m<clock s -> advances n (While e p) m) ->
advances n (While e p) s.
Proof.
intros N P Q r t k Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !source_work_unfold;cbn[work_layer];unfold enters_loop;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as <- _;contradiction].
destruct(negb _);[|injection E as <- <-;exists k;split;[exact L|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=4)by(unfold toll;destruct(cheap p);[lia|];destruct(Nat.eqb _ _);[destruct(calls_pair p)|];lia).
rewrite <-!source_work_unfold.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m (k-1-N.of_nat(toll n p)) Plain C B ltac:(intros ->;injection E as <- _;contradiction)
ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&R&T).
destruct(sparse_run (toll n p)(mark n p)(dec_clock s)(k-1) a m j ltac:(lia) R ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:6*clock m<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[repeats_loop];try solve[injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia) r t j Plain CM E Good Nt J)as(l&V&Y&U);cbn[mark] in Y,U;
exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qc50.

Module QdKx.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QbTQ QbZV.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple (p:prog 64):Prop:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False
|_=>True end.
Lemma simple_run n p (s:state 64 F):simple p -> advances n p s.
Proof.
intros A r t k P C E Good Nt L;exists k;pose proof (bare_same n p P) as H.
destruct p;try contradiction;try discriminate P;
cbn [mark] in H|-*;rewrite evaluate_eqn in E|-*;cbn [evaluate_body] in E|-*;
rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;
unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;
cbn [painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];
repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? end;
injection E as <- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[exact L|split;[reflexivity|rewrite !source_work_unfold;cbn [work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End QdKx.

Module QdKy.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QbTQ QbZV.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q (s:state 64 F):
advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n (Seq p q) s.
Proof.
intros P Q r t k Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !source_work_unfold;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k U C A ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction) L)as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as <- <-;exists j;split;[exact J|split;[reflexivity|now rewrite <-!source_work_unfold,D]].
- destruct(Q m eq_refl r t j V (eq_trans(evaluate_code_invariant _ _ _ _ A) C) E Good Nt J)as(l&T&R&W).
exists l;split;[exact T|split;[exact R|now rewrite <-!source_work_unfold,D,W]].
Qed.
Lemma if_run n e p q (s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as <- _;contradiction].
destruct(negb _).
- destruct(P r t k U C E Good Nt L)as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite <-!source_work_unfold,W]].
- destruct(Q r t k V C E Good Nt L)as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite <-!source_work_unfold,W]].
Qed.
Lemma dec_run n x sh e p (s:state 64 F):
(forall v,advances n p(set_locals(locals s |+ (x,v))s)) -> advances n (Dec x sh e p) s.
Proof.
intros P r t k Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as <- _;contradiction].
destruct(bool_decide _);[|injection E as <- _;contradiction].
set(z:=set_locals(locals s |+ (x,v))s) in *.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as <- <-.
destruct(P v a m k Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite <-!source_work_unfold,W]].
Qed.
End Marked.
End QdKy.

Module QdKz.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QbTQ QbZV Qc50.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p (m:state 64 F),(n<=4)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=4)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H;cbn [mark] in H|-*.

rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];unfold call_work;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as <- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[Pl Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s)) in *.
change(set_locals ls(dec_clock(painted s k)))with(painted z (k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=5)by(unfold levy;repeat match goal with |-context[if ?b then _ else _]=>destruct b end;lia).
destruct(paid_prefix (levy f)(mark(reserve f)b) z (k-1) ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH (reserve f) b z (reserve_limit f) ltac:(lia) a m (k-1-N.of_nat(levy f)) Pl C Body
ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&R&T).
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as <- _;contradiction|injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as <- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m)) in *.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as <- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia) a u j Plain CM Y Good Nt J)as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n (o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=
match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=4)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n (Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !source_work_unfold;cbn[work_layer];unfold call_work;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as <- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[Pl Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as <- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s)) in *.
change(set_locals ls(dec_clock(painted s k)))with(painted z (k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=5)by(unfold levy;repeat match goal with |-context[if ?b then _ else _]=>destruct b end;lia).
destruct(paid_prefix (levy f)(mark(reserve f)b) z (k-1) ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH (reserve f) b z (reserve_limit f) ltac:(lia) a m (k-1-N.of_nat(levy f)) Pl C Body
ltac:(intros ->;injection E as <- _;contradiction) ltac:(intros ->;injection E as <- _;contradiction) ltac:(lia))as(j&J&R&T).
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as <- _;contradiction|injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind] in *;try solve[injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:try match goal with |-context[negb ?b]=>destruct(negb b);[injection E as <- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)
by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as <- <-;exists j;destruct rk;split;try exact J;split;reflexivity|injection E as <- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as <- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as <- _;contradiction].
all:destruct(andb _ _);[|injection E as <- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in *;
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia) r t j Plain CM E Good Nt J)as(l&V&U&G);
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End QdKz.

Module QdKA.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qbgc.
Import SourceDeclarations.

Open Scope N_scope. Open Scope hol_string_scope.
Import Qa3M QbEX QgT.
Local Open Scope fmap_scope.
Import QbTQ QbZV Qc50 QdKx QdKy QdKz.
Local Opaque orig_table shadow_table bare statement_steps evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p (s:state 64 F):(n<=4)%nat->advances n p s.
Proof.
assert(B:forall cap n p (s:state 64 F),clock s<N.of_nat cap ->(n<=4)%nat ->advances n p s).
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
exact(B (Datatypes.S(N.to_nat(clock s))) n p s ltac:(lia)).
Qed.
End Marked.
End QdKA.

Module Qc51.
 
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
Import QbTU QbTV QG Qhx Qak.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qa9K Qa3M.

Import panProps.
Lemma nonfailure (s:panSem.state 64 HostMemory) k r t out :
evaluate(entry_call,set_clock k s)=(r,t) -> source_outcome r out ->
semantics s (strlit "main") <> Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change (Call None (strlit "main") []) with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j (conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k (conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as <- _.
destruct a as[[]|];exact (False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames [] early=Some [].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace (MAP FST(functions early)) with (MAP FST(functions structured));[exact structured_names|].
vm_cast_no_check(eq_refl (MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qc51.

Module Qc52.
 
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
Import QbTU QbTV QG Qhx Qak.
Local Opaque structured simplified guestAst sourceDeclarations.

Import Qa9K Qa3M.

Import panProps.
Import Qc51.
Theorem early_entry input s0 k r t :
evaluate_decls (set_structs [] (sourceInitialState input)) shadow=Some s0 ->
evaluate (entry_call,set_clock k s0)=(r,t) -> r<>Some panSem.Error ->
exists c0 ct, evaluate_decls (set_structs [] (sourceInitialState input)) early=Some c0 /\
evaluate (entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t /\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set (initial := set_structs [] (sourceInitialState input)) in *.
assert (start_rel : pan_simpProof.state_rel initial initial (code initial)).
{ split; [unfold initial; reflexivity|]. split; [auto|].
intros f ps p sh lookup. change (FLOOKUP FEMPTY f=Some (ps,(p,sh))) in lookup; discriminate lookup. }
destruct (pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D) as [c0 [decls rel]].
destruct rel as [R [_ translated]]. exists c0,(set_code (code c0) t). split; [exact decls|].
split; [|split; reflexivity].
replace (set_clock k c0) with (set_code (code c0) (set_clock k s0)) by (rewrite R at 2; destruct s0; reflexivity).
exact (pan_simpProof.compile_correct_aux entry_call (set_clock k s0) r t (code c0) E good translated).
Qed.


Definition shadow_run input out events cap:=exists s0 res t,
evaluate_decls (set_structs [] (sourceInitialState input)) shadow=Some s0 /\
evaluate(entry_call,set_clock cap s0)=(res,t) /\ source_outcome res out /\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
semantics_decls (sourceInitialState input) (strlit "main") early<>Fail ->
observe_decls k (sourceInitialState input) (strlit "main") early =
observe_decls (SUC k) (lowered_initial input mem ls) (strlit "main") later.
Proof.
intros memory_ok src. unfold later.
pose proof (source_globals_allocatable input) as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc; cbn [THE] in alloc. rewrite source_globals_size in alloc.
destruct alloc as (_ & disjoint & outside & fits).
apply (globals_clock_transfer k _ _ _ _ (bytes_in_word*n2w globalsWords)%w
(addresses (top_addr (sourceInitialState input)) globalsWords) mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute; reflexivity|]. split; [vm_compute; intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm; exact fits|]. split.
- rewrite early_identity; apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr = mem addr) ->
shadow_run input out events cap ->
exists ctx s r t,
decs_stcnames [] later=Some ctx /\
evaluate_decls (set_structs ctx (lowered_initial input mem ls)) later=Some s /\
evaluate (entry_call,set_clock (SUC cap) s)=(r,t) /\ source_outcome r out /\ events=io_events (ffi t).
Proof.
intros M (s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert (priced : observe_decls cap (sourceInitialState input) (strlit "main") early = Some (r,events)).
{ unfold observe_decls; rewrite early_context,D. unfold observe_clock; change (TailCall (strlit "main") []) with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct (extract_clocked_run _ _ _ _ _ _ priced) as (ctx & s & u & C & A & R & same).
exists ctx,s,r,u; repeat split; try assumption; symmetry; exact same.
Qed.
End Qc52.

Module Qcgt.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Import QbEX.
Import QOy.
Local Opaque evaluate.
Lemma no_brk {F} p:straight p=true ->
forall (st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [straight];intros C st u E;try discriminate C.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IH _ A _ _ R)|exact (IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst [[tag [var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as [[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->
forall (st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [safe];intros C st u E;try discriminate C;
try solve[exact(while_catches_continue _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with
| context[match ?x with _=>_ end]=>destruct x
end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IH _ A _ _ R)|exact (IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst [[tag [var h]]|]]|];try discriminate E;
repeat match type of E with
|context[if ?test then _ else _]=>destruct test
|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v)
|context[match dst with _=>_ end]=>destruct dst as [[? ?]|]
end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as -> _;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Section Simulation.
Variable defs:list (funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb (ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid (p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=
fst out<>Some panSem.TimeOut ->
let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st))%Z in
(fst(fst(flows 9 a5 p))<=balance)%Z /\
(fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\
(forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run (f:@subrun F) p := forall st k,valid p=true -> code st=env defs ->
f p st=Some k -> paid p st k (evaluate(p,st)).
Lemma tick_exit p (st u:state 64 F) r:
is_t p=true -> evaluate(p,st)=(Some r,u) -> r=panSem.TimeOut.
Proof. intros T E;destruct p;try discriminate T.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(clock st=?0);congruence. Qed.
Ltac cash:=
unfold paid in *;cbn [fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar] in *;
let Nt:=fresh in intro Nt;try solve[exfalso;apply Nt;reflexivity];
repeat match goal with H:?r<>Some panSem.TimeOut -> _ |- _ =>specialize(H ltac:(congruence)) end;
repeat match goal with H:_ /\ _|-_=>destruct H end;
try match goal with |-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q) eqn:T;
[try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>exfalso;apply Nt;f_equal;exact(tick_exit _ _ _ _ T H) end]|]end;
try match goal with B:straight _=_|-_=>rewrite B in * end;
(split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);
repeat match goal with H:forall v,?r=Some(panSem.Return v) -> _ |- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H] end;
repeat match goal with H:?r=None -> _ |- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H] end;try match goal with |-context[if straight ?q then _ else _]=>destruct (straight q) end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower : (forall p,priced_run lower p) ->
forall p,priced_run (work_layer charge lower) p.
Proof.
intros low p;induction p;intros st k V M W;
lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q) as AB end.
all:try discriminate V.
all:try solve [lazymatch type of W with work_layer _ _ ?q _=_ =>
pose proof (source_cost_sound q 0 eq_refl st) end;
cbn [work_layer] in W;injection W as <-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn [safe] in V;try apply Bool.andb_true_iff in V as [V1 V2].
all:rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate;
cbn [work_layer] in W.
- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try (try injection W as <-; cash).
destruct (work_layer charge lower p _) as [n|] eqn:A; [|discriminate W].
pose proof (IHp (set_locals (locals st |+ (m,v)) st) _ V M A) as C. destruct (evaluate (p,_)); injection W as <-.
cash.
- destruct (work_layer charge lower p1 st) as [n|] eqn:A;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E; try discriminate W;
pose proof (IHp1 _ _ V1 M A) as C; rewrite E in C; cbn [snd] in *.
+ injection W as <-; cash.
+ destruct (work_layer charge lower p2 t) as [more|] eqn:B; [|discriminate].
pose proof (IHp2 _ _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cash.
- destruct (eval st e) as [[[w]|vals|name vals]|]; try (try injection W as <-; cash).
destruct (negb _); match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer charge lower q t) eqn:A; [|discriminate W];
match goal with IH : priced_run _ q |- _ => pose proof (IH _ _ ltac:(assumption) M A) end end;
injection W as <-; cash.
- apply Z.leb_le in V1. unfold enters_loop in W. destruct (eval st e) as [[[w]|vals|name vals]|]; try (try injection W as <-; cash).
destruct (negb (bool_decide _)); [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
cbn [negb andb] in W. rewrite ?fix_clock_evaluate.
destruct (work_layer charge lower p (dec_clock st)) as [n|] eqn:A;
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E; try discriminate W.
pose proof (IHp (dec_clock st) _ V2 M A) as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br (dec_clock st) t)as NB|].
all:destruct r as [[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E]; cbn [repeats_loop] in W;
try solve [injection W as <-; cash].
all: destruct (lower (While e p) t) as [more|] eqn:B; [|discriminate W];
pose proof (low (While e p) t _ Whole (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B); injection W as <-; cash.
- rename V into V2. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; destruct o as [[dest [[tag [var h]]|]]|];cash].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; destruct o as [[dest [[tag [var h]]|]]|];cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;destruct o as [[dest [[tag [var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee defs OK _ _ _ _ _ _ M L) as [valid credit]. unfold surplus in credit.
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. subst entry.
destruct r as [[]|]; destruct o as [[dest [[tag [var h]]|]]|]; cbn beta iota in W,V2;
try solve [injection W as <-; cash].
all: repeat match goal with
| |- context [if ?test then _ else _] => destruct test
| dest : option (varkind * _) |- _ => destruct dest as [[? ?]|]
| |- context [FLOOKUP ?m ?v] => destruct (FLOOKUP m v)
end; try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
try solve [injection W as <-; cash].
all: match goal with |- context [evaluate (?h,?u)] =>
destruct (lower h u) as [more|] eqn:B; [|discriminate W];
pose proof (low h u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D end;
injection W as <-; cash.
- rename V into V2. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|]; [|try injection W as <-; cash].
destruct (lookup_code _ _ _) as [[body [ls sh]]|] eqn:L; [|try injection W as <-; cash].
destruct (clock st =? 0) eqn:Z; [apply N.eqb_eq in Z; injection W as <-;cash|].
rewrite ?fix_clock_evaluate.
set (entry:=set_locals ls (dec_clock st)) in *.
destruct (lower body entry) as [n|] eqn:A; [|destruct (evaluate (body,entry)); discriminate W].
destruct (rate_callee defs OK _ _ _ _ _ _ M L) as [valid credit]. unfold surplus in credit.
pose proof (low _ entry _ valid M A) as C.
destruct (evaluate (body,entry)) as [r t] eqn:E. subst entry.
destruct r as [[]|]; cbn beta iota in W;
try solve [injection W as <-; cash].
destruct (andb _ _); [|injection W as <-; cash].
match type of W with context [lower ?q ?u] =>
destruct (lower q u) as [more|] eqn:B; [|discriminate W];
pose proof (low q u _ V2 (eq_trans (evaluate_code_invariant _ _ _ _ E) M) B) as D; destruct (evaluate (q,u)) end.
injection W as <-; cash.
- injection W as <-;destruct(clock st =? 0);cash.
Qed.
Theorem priced_work_clock p (s:state 64 F) k :
valid p=true -> code s=env defs -> source_work charge p s=Some k ->
paid p s k (evaluate(p,s)).
Proof.
assert (H:forall d p,priced_run (work_at charge d) p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qcgt.

Module QdKB.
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
Import Qbbu QN QaF Qjt QbB QaO.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import QbEX Qa3M.
Lemma allowance_ok: List.forallb (ok 9 a5)(functions shadow)=true /\ fst(a5(strlit "main"))= (-7)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb (ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End QdKB.

Module Qcr0.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb7u QcgR QN2 QaO QaF QG Qak QN QS9 QcgS Qo0.
Open Scope N_scope.
Import ZArith.
Import QbsH QBv Qwv QcW3 Qbgc QcW4.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import QbMp Qa3M QbTQ QbZV QdKA Qc52.
Import QbEX Qcgt QdKB.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-15)%Z.
Proof. unfold entry_call;cbn [flows fst snd];rewrite (proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks (n:N):=(n+15)/9.
Lemma dominates p:bare p<=statement_steps p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:
input_work_budget input out budget -> input_clock_budget input out (budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(source_work_total statement_steps entry_call (set_clock k s0)) as [n W].
pose proof(bounded _ _ _ _ _ _ D I E O W) as Price.
rewrite guest_ast_structs_empty in D;injection D as <-.
rewrite <-source_declarations_evaluation in I.
assert(M:panSem.code (set_clock k s0)=orig_table) by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qcgt.priced_work_clock _ unmarked_ok statement_steps dominates entry_call (set_clock k s0) n eq_refl M W) as Paid.
rewrite E in Paid;unfold Qcgt.paid in Paid;destruct (Paid ltac:(cbn[fst];intros ->;exact O)) as [P _];rewrite marked_floor in P.
cbn [snd clock set_clock] in P;unfold budget_ticks;lia.
Qed.
Theorem shadow_paid input out events budget:
sourceBehaviour input=Terminate out events ->
input_work_budget input out budget -> shadow_run input out events (budget_ticks budget).
Proof.
intros src bounded;destruct(finite_source_run _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(source_work_total statement_steps entry_call (panSem.set_clock k s))as[n W].
pose proof(bounded _ _ _ _ _ _ S D E O W)as Price.
rewrite guest_ast_structs_empty in S;injection S as <-.
rewrite <-source_declarations_evaluation in D.
assert(M:panSem.code(panSem.set_clock k s)=orig_table)by exact(evaluate_decls_functions _ _ s D).
assert(ok:r<>Some panSem.TimeOut)by(intros ->;exact O).
destruct(marked_runs 0%nat entry_call (panSem.set_clock k s) ltac:(lia) r t (6*k) eq_refl M E ltac:(intros ->;exact O) ok (N.le_refl _))as(l&_&R&G).
rewrite W in G.
set(u:=panSem.set_code shadow_table s).
change (panSem.evaluate(entry_call,panSem.set_clock (6*k) u)=(r,painted t l))in R.
change (source_work bare entry_call(panSem.set_clock (6*k) u)=Some n)in G.
pose proof(Qcgt.priced_work_clock _ (proj1 allowance_ok) bare (fun _=>N.le_refl _) entry_call (panSem.set_clock (6*k) u) n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold Qcgt.paid in Paid;specialize(Paid ok);destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:6*k<=b+l)by(cbn[snd painted panSem.clock panSem.set_code panSem.set_clock] in P;unfold b,budget_ticks;lia).
set(used:=6*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock (6*k)u)-panSem.clock(painted t l))(panSem.set_clock(6*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _ (b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t (b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End Qcr0.

Module QdKC.
 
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
Import QbTU QbTV QG Qhx Qak.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa9K.
Import QaER QbsH.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qa3M Qc51 Qc52 Qc5Y.
Lemma down_ok:Qa3M.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl Qa3M.down). Qed.
Lemma local_limit:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qa3M.down early.
Theorem local_crep_run input mem out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
shadow_run input out events cap ->
exists res u, crepSem.evaluate (crepLang.Call None (strlit "main") [],
crepSem.set_clock (SUC cap) (local_initial input mem))=(res,u) /\
crep_outcome res out /\ events=io_events (crepSem.ffi u).
Proof.
intros M price. destruct (local_globals_run input mem FEMPTY out events cap M price)
as (ctx & st & r & final & C & D & E & O & obs).
destruct (crep_decls_at (SUC cap) (lowered_initial input mem FEMPTY)
(local_initial input mem) later (strlit "main") ctx st r final out)
as (res & u & run & out_ok & clocks & fs).
- unfold state_rel; repeat split; reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold local_initial;cbn [code set_code];rewrite down_ok;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact local_limit.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u; split; [exact run|]. split; [exact out_ok|now rewrite <-fs].
Qed.
End QdKC.

Module Qb65.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf QW0 QYt Qd0 QY.
Import QwR QadC QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Local Opaque root_lookup.

Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Local Opaque root_lookup.

Import alignment.
Import QbqQ Qhv.
Definition blocks {F} (s:state 64 F):=(lift(heap_credit(globals s))+7)/8.
Lemma blocks_le {F} (s t:state 64 F):below_heap s t->blocks t<=blocks s.
Proof. intro L;unfold blocks;apply N.div_le_mono;[lia|];apply N.add_le_mono_r,lift_mono,L. Qed.
Lemma alloc_blocks {F} n pc ls rt (s t:state 64 F) v:code s=guest_table ->lookup_code guest_table (strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros C L E Pos;pose proof(alloc_room _ _ _ _ _ _ _ C L E)as Lt.
unfold room in Lt.
unfold lookup_code in L;rewrite alloc_lookup_fields in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(heap_alloc_return _ _ n v) in E;[|exact C|reflexivity];destruct E as (p & Old & Room & Cap & _ & _ & Writes).
assert(A:=aligned_heap_next p n);apply aligned_w2n in A;change(w2n(heap_next p n) mod 8=0)in A.
assert(B:lift(heap_credit(globals t)) mod 8=0).
{ unfold lift,heap_credit;rewrite Writes,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn [ValWord].
destruct(N.leb_spec (w2n(heap_next p n))(w2n heap_limit));[|lia].
destruct(N.ltb_spec(w2n heap_limit)(w2n heap_limit-w2n(heap_next p n)));[lia|].
pose proof(N.div_mod (w2n(heap_next p n)) 8 ltac:(lia)).
change(w2n heap_limit)with 2952790016 in *.
apply N.mod_divide;[lia|exists (369098752-w2n(heap_next p n)/8);lia]. }
unfold blocks;set(a:=lift(heap_credit(globals t)))in *;set(b:=lift(heap_credit(globals s)))in *.
pose proof(N.div_mod a 8 ltac:(lia));pose proof(N.div_mod (a+7) 8 ltac:(lia));pose proof(N.div_mod (b+7) 8 ltac:(lia)).
pose proof(N.mod_lt (b+7) 8 ltac:(lia));lia.
Qed.
Lemma bound_blocks {F} key sh e q (s t:state 64 F) v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh (strlit "alloc") [e] q,s)=(Some(panSem.Return v),t) ->0<w2n n->blocks t<blocks s.
Proof.
intros Chk M Ev E Pos;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & (vs & Args & L & Ck) & B & Q & G).
cbn [extra.OPT_MMAP] in Args;rewrite Ev in Args;injection Args as <-;rewrite(proj1 M)in L.
pose proof(alloc_blocks _ _ _ _(dec_clock s)z rv(proj1 M)L B Pos)as Drop;change(blocks(dec_clock s))with(blocks s)in Drop.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk (Mz:mapped(set_var key rv(set_locals(locals s)z))) Q I)as Le;unfold below_heap in Le;cbn [set_var set_locals globals] in Le.
refine (N.le_lt_trans _ _ _ _ Drop);apply blocks_le;unfold below_heap;rewrite G;exact Le.
Qed.
End Qb65.

Module QcIx.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
 
Import QPS QbqQ Qb65.
Definition ridge:=While (fst trie_row_parts) trie_row.
Definition ridge_mark(p:prog 64):=match p with While _ (DecCall _ _ f _ _)=>bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Theorem ridge_arenas {F}(start u:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start ridge u ->guest_arenas u.
Proof.
intros M B U P Time Site.
refine(paired_source_arena ridge_mark start u ridge lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcIx.

Module QdKD.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf QW0 QYt Qd0 QY.
Import QwR QadC QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Local Opaque root_lookup.

Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Local Opaque root_lookup.

Import alignment.
Import QbqQ Qhv.
Import Qb65.
Lemma nibble_blocks {F} (len:N)(s t:state 64 F) v:mapped s ->has_word s(strlit "klen")(n2w len) ->1<=len<=9 ->evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
blocks t<blocks s.
Proof.
intros M K Len E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn [function_body guestFn_mpt_nibble_key body] in A.
rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|] end;try(injection A as <- <-;discriminate E).
destruct(bool_decide _);cbn [negb] in A.
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;injection A as <- <-.
unfold key_long in E;cbn [function_body guestFn_mpt_nibble_key body] in E.
refine(bound_blocks _ _ _ _ s t v (n2w(2*len)) _ M _ E _);[vm_compute;reflexivity| |rewrite w2n_n2w,N.mod_small;[lia|change (dimword 64)with 18446744073709551616;lia]].
cbn [eval extra.OPT_MMAP];unfold has_word in K;rewrite K;rewrite <-word_mul_n2w;reflexivity.
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(mapped_preserved _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+ injection A as <- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn [evaluate_body] in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+ pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
* injection E as -> <-.
assert(Lt:blocks u<blocks u1).
{ refine(bound_blocks _ _ _ _ u1 u v (n2w 64) _ M1 _ A _);vm_compute;reflexivity. }
exact(N.lt_le_trans _ _ _ Lt (blocks_le s u1 Le)).
* exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st & y & Q).
destruct(sequence_normal _ _ _ _ Q)as(z & _ & R).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.
Lemma indexed_set_blocks {F}(s:state 64 F) a b e c d (len:N):mapped s ->eval s e=Some(ValWord(n2w len))->1<=len<=9 ->
forall body ls rt v z,QJ.entry_call s (strlit "mpt_set")[a;b;e;c;d] body ls rt ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->blocks z<blocks s.
Proof.
intros M Arg Len body ls rt v z (vs & Args & L & Ck) B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as <- <- <-|discriminate L].
cbn [extra.OPT_MMAP] in Args;rewrite Arg in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as <-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w len)))by reflexivity.
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2 & l2 & rt2 & rv & u & y & (vs2 & Args2 & L2 & Ck2) & B2 & Q & G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as <- <- <-|discriminate L2].
cbn [extra.OPT_MMAP] in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as <-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:blocks u<blocks e2)by(refine(nibble_blocks len e2 u rv Me _ Len B2);reflexivity);change(blocks e2)with(blocks s)in Lt end.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn [set_var set_locals globals] in Le;refine(N.le_lt_trans _ _ _ _ Lt);apply blocks_le;unfold below_heap;rewrite G;exact Le.
Qed.
End QdKD.

Module QdKE.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf QW0 QYt Qd0 QY.
Import QwR QadC QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Local Opaque root_lookup.

Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Local Opaque root_lookup.

Import alignment.
Import QbqQ Qhv.

Import QuS QFB QacH.
Lemma key_length {F}(s t:state 64 F) vs pc ls sh v:
mapped s->lookup_code guest_table(strlit "rlp_encode_word")vs=Some(pc,(ls,sh))->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t)->
exists n:N,v=ValWord(n2w n) /\ 1<=n<=9.
Proof.
intros M L E;unfold lookup_code in L;destruct(FLOOKUP guest_table _)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as [_ Sh];apply bool_decide_spec in Sh.
set(x:=set_locals _(dec_clock s))in E.
assert(W:world_is x {|wm:=memory x;wg:=fun a=>FLOOKUP(globals x)a|})by(split;auto).
destruct(source_work_total statement_steps b x)as[k K].
assert(A:List.map snd ps=List.map (shape_of (a:=64)) vs).
{ clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]]. }
destruct(encode_word_spec F ps b ret D x _ vs (fun _=>True) (fun u _ _=>word_in 1 9 u)
M W eq_refl A (conj (fun _ _=>I)(fun _ _ _ _ P=>proj2 P)) _ _ _ E ltac:(discriminate) K)as[w [_ V]].
destruct v as[[a]| |];try contradiction;exists(w2n a);rewrite n2w_w2n;split;[reflexivity|exact V].
Qed.
End QdKE.

Module QdKF.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ QvQ Qrz QbV.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf QW0 QYt Qd0 QY.
Import QwR QadC QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Local Opaque root_lookup.

Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Local Opaque root_lookup.

Import alignment.
Import QbqQ Qhv.
Import Qb65.
Import QdKD QdKE QPS QaB Qa0.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,QJ.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as <-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.

Lemma indexed_blocks {F}(s t:state 64 F):mapped s->evaluate(trie_row,s)=(None,t)->blocks t<blocks s.
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ s t E) as (vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(v & Call & Last).
rewrite(proj1 M)in Look.
destruct(key_length s z vs p ls sh val M Look Run)as[n [-> Len]].
assert(B:blocks z<=blocks s).
{ apply blocks_le;unfold below_heap.
unfold lookup_code in Look.
assert(D:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(function_body guestFn_rlp_encode_word,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look as <- <- <-|discriminate Look].
match type of Run with evaluate(_,?st)=_=>refine(body_fits (heap_credit(globals s)) _ st z _ _ _ _ M (N.le_refl _) Run) end;vm_compute;reflexivity. }
set(mid:=set_var (strlit "klen") (ValWord(n2w n)) (set_locals (locals s) z)) in *.
assert(Map:mapped mid) by exact(mapped_preserved _ _ _ _ Run M).
destruct(call_none _ _ mid v Call)as(pc&ls1&rt&rv&out&Enter&Back&->).
assert(K:eval mid (Var Local(strlit "klen"))=Some(ValWord(n2w n))).
{ unfold mid;cbn [eval set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "klen"=strlit "klen"));congruence. }
pose proof(indexed_set_blocks mid _ _ _ _ _ n Map K Len _ _ _ _ _ Enter Back)as Drop.
rewrite evaluate_eqn in Last;cbn[evaluate_body]in Last.
repeat match type of Last with context[match ?x with _=>_ end]=>destruct x eqn:?|context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate Last;injection Last as <-.
exact(N.lt_le_trans _ _ _ Drop B).
Qed.
End QdKF.

Module Qc53.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QPS QbqQ Qb65 QcIx QdKF QeU QcG Qaa QJ Qae.
Theorem ridge_budget {F} root (start:state 64 F) b:(forall s,reached root start ridge s->blocks s<=31457280)->reached_budget root start trie_row b ->
let g:=fst trie_row_parts in let c:=statement_steps (While g trie_row) in
reached_budget root start (While g trie_row) (c+(c+b)*31457281).
Proof.
intros Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+blocks st).
assert (Bound:h<=c+(c+b)*rank s).
{ eapply (ranked_fine_work statement_steps g trie_row (fun st k=>mapped st /\ reached root start (While g trie_row) st /\ k=rank st) b);
[|exact(conj M (conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u [Map [At ->]] G nz clk B nt.
assert(Row:reached root start trie_row (dec_clock st)) by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price (dec_clock st) res u j Row Map B nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
- exfalso;exact(no_continue_checked trie_row eq_refl _ _ B).

- exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with (w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(indexed_blocks (dec_clock st) u Map B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank;pose proof(Limit s Reached);lia.
Qed.
Lemma blocks_cap {F}(s:state 64 F):guest_arenas s -> blocks s<=31457280.
Proof.
intros(h&fp&sp&(Ph&_)&(Low&High&_)).
unfold blocks,lift,heap_credit;rewrite Ph;cbn [ValWord].
rewrite(proj2(N.leb_le (w2n h)(w2n heap_limit)) High).
destruct(N.ltb_spec(w2n heap_limit)(w2n heap_limit-w2n h));[lia|].
change(sourceBase<=w2n h)in Low.
change(sourceBase)with 2701131776 in Low;change(w2n heap_limit)with 2952790016.
apply N.lt_succ_r,N.div_lt_upper_bound;lia.
Qed.
End Qc53.

Module QdKG.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx QJ.
Import QJU QPS QyE.
Import QKQ Qchm QwZ.
Import Q7v Qc53 QcIx Qb65.
Definition ridge_extra row (g:exp 64)(body:prog 64):=Some((statement_steps(While g body)+row)*31457281).
Definition ridge_work (update digest:N):=125829251+31457281*(340+update)+digest.
Lemma ridge_reflects update digest:normal_quote_using (ridge_extra(340+update))(sized_trie_prices update digest)(function_body guestFn_build_mpt_indexed)=Some(ridge_work update digest).
Proof.
unfold function_body;cbn [guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn [ridge_extra prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;
unfold ridge_work;lia.
Qed.

Lemma ridge_loop {F} root (start:state 64 F) b:
(forall s,reached root start ridge s->blocks s<=31457280)->reached_budget root start trie_row b ->
reached_loops root start (ridge_extra b)(function_body guestFn_build_mpt_indexed).
Proof.
intros Lim Row;unfold function_body;cbn [guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as <-;exact(ridge_budget root start b Lim Row).
Qed.
Local Opaque trie_row sized_trie_prices ridge_extra trie_trip_limit guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root (start:state 64 F) update digest:
(forall s,reached root start ridge s->blocks s<=31457280)->
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_budget root start (function_body guestFn_build_mpt_indexed)(ridge_work update digest).
Proof.
intros Lim U R;pose proof(sized_trie_prices_valid _ _ _ _ U R) as Env.
apply(reached_quote_with_loops root start (ridge_extra(340+update))(sized_trie_prices update digest) Env);
[apply ridge_loop;[exact Lim|];exact(reached_quote_sound root start _ _ Env trie_row _ (default_loops _) (sized_trie_row_reflects update digest))|exact(ridge_reflects update digest)].
Qed.
End QdKG.

Module Qcgu.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G QaEb QKb QvQ QaLJ QdG QaA4 QgF QaTp.
Import Qb3 QGQ QJU QJ QalP QJw QwY Qvi Qfn Qlx QBv QrX Qsa Qwv QFC QDl.
Import Qa9x Q4p QacI Qamx QbZh Qa9y QrL Qbt2 Q7v Q0Y QyE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Import Qav Qfb Qdk Qvt Qb65 Qc53 QdKG QcIx.
Definition trie_price:N:=Eval vm_compute in ridge_work set_price root_price.
Lemma trie_price_checked:ridge_work set_price root_price=trie_price.
Proof. vm_compute;reflexivity. Qed.
Definition trie_params:=match FLOOKUP guest_table(strlit "build_mpt_indexed")with Some(ps,_)=>ps|None=>[] end.
Definition with_trie:list(mlstring*N):=(strlit "build_mpt_indexed",trie_price)::trie_tops++trie_layers.
Theorem sharp_trie_phase:phase_ok PayloadTrie trie_price.
Proof. rewrite <-trie_price_checked;
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts) (covered_both _ _ sharp_set sharp_root))).
intros input ctxt s0 k ((D&Facts)&U&R).
refine(ridge_trie_budget _ _ _ _ _ U R).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(Un & P).
intros st At;exact(blocks_cap _ (ridge_arenas _ _ 0 M B Un P (N.le_0_l _) At)). Qed.

Definition requests_cost:N:=19129549129210.
Lemma requests_checked:cell_body walk_table(function_body guestFn_encode_execution_requests)=Some requests_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma requests_known:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition header_layers:=(strlit "compute_requests_hash",QcrY.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::with_trie.
Definition payload_price:N:=Eval vm_compute in match counted_quote(over header_layers)2(function_body guestFn_payload_header)with Some k=>k|None=>0 end.
Print payload_price.
Lemma payload_checked:counted_quote(over header_layers)2(function_body guestFn_payload_header)=Some payload_price.
Proof. vm_compute;reflexivity. Qed.
Lemma trie_decl:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some(trie_params,(function_body guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque over trie_price payload_price requests_cost withdrawal_cost.
Theorem sharp_header_phase:phase_ok Header payload_price.
Proof.
refine(covered_quote _ _ _ _ payload_checked).
refine(covered_put _ _ _ _ _ _ _ Qa9x.requests_decl (covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(QcrY.requests_hash_work _). }
refine(covered_put _ _ _ _ _ _ _ requests_known(covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(cell_body_sound _ _ _ _(walk_table_sound _)requests_checked). }
refine(covered_put _ _ _ _ _ _ _ withdrawal_decl(covered_map _ _ _ covered_setup)).
2:{ intros input ctxt s0 k _;apply everywhere_reached;exact(withdrawal_budget _). }
exact(covered_put _ _ _ _ _ _ trie_env_covered trie_decl sharp_trie_phase).
Qed.
End Qcgu.

Module Qcr1.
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
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

Import stack_rawcallProof.
Import Qb60.

 
Section StackRawcall.
Context {a:N}.
Definition comp_seq (p1 p2 : prog a) (i : spt N) (default : prog a) : prog a :=
match dest_case p1 p2 with
| Some (k, dest) =>
match lookup dest i with
| None => default
| Some l =>
if l =? k then RawCall dest else
if l <? k then Seq (StackFree (k - l)) (RawCall dest) else
Seq (StackAlloc (l - k)) (RawCall dest)
end
| _ => default
end.

 
Fixpoint comp (i : spt N) (p : prog a) : prog a :=
match p with
| Seq p1 p2 => comp_seq p1 p2 i (Seq (comp i p1) (comp i p2))
| If c r ri p1 p2 => If c r ri (comp i p1) (comp i p2)
| Loop p1 => Loop (comp i p1)
| Call (Some (p1, (lr, (l1, l2)))) dest None =>
Call (Some (comp i p1, (lr, (l1, l2)))) dest None
| Call (Some (p1, (lr, (l1, l2)))) dest (Some (p2, (k1, k2))) =>
Call (Some (comp i p1, (lr, (l1, l2)))) dest (Some (comp i p2, (k1, k2)))
| _ => p
end.

 
Definition comp_top (i : spt N) (p : prog a) : prog a :=
match p with Seq p1 p2 => Seq (comp i p1) (comp i p2) | _ => comp i p end.

 
Definition compile (prog0 : list (N * prog a)) : list (N * prog a) :=
let i := collect_info prog0 LN in
MAP (fun '(n, b) => (n, comp_top i b)) prog0.



 
Ltac syn_cases IH :=
match goal with b : prog _ |- _ => destruct b end; cbn [comp];
try match goal with
| o : option (prog _ * _) , o0 : option (prog _ * _) |- _ =>
destruct o as [[p1 [lr [l1 l2]]]|]; [destruct o0 as [[p2 [k1 k2]]|]|]
end;
try match goal with
| |- context [comp_seq ?b1 ?b2 ?i _] =>
unfold comp_seq;
let Ed := fresh "Ed" in
destruct (dest_case b1 b2) as [[k dest]|] eqn:Ed;
[ apply dest_case_SOME in Ed; destruct Ed as [-> ->];
destruct (lookup dest i) as [l|];
[ destruct (l =? k); [|destruct (l <? k)] | ]
| ]
end;
cbn [comp].

Ltac rw_ih IH := repeat (rewrite IH by (cbn [psz]; lia)).

Ltac top_cases aux :=
unfold comp_top; match goal with p : prog _ |- _ => destruct p end;
rewrite ?aux; try reflexivity.

Lemma get_labels_comp_aux (i : spt N) : forall e : prog a, get_labels (comp i e) = get_labels e.
Proof.
intros e; induction e as [e IH] using psz_ind.
syn_cases IH; cbn [get_labels]; rw_ih IH; rewrite ?(proj1 UNION_EMPTY), ?(proj2 UNION_EMPTY); reflexivity.
Qed.

 
Theorem get_labels_comp : forall i (e : prog a),
get_labels (comp i e) = get_labels e /\ get_labels (comp_top i e) = get_labels e.
Proof.
intros i e; split; [apply get_labels_comp_aux|].
top_cases (get_labels_comp_aux i). cbn [get_labels]; rewrite !get_labels_comp_aux; reflexivity.
Qed.

Theorem MAP_FST_compile : forall (code0 : list (N * prog a)), MAP FST (compile code0) = MAP FST code0.
Proof.
intros code0; unfold compile; generalize (collect_info code0 LN) as i; intros i.
induction code0 as [|[n p] l IH]; cbn; [reflexivity|]. rewrite IH; reflexivity.
Qed.

Theorem domain_fromAList_compile : forall (code0 : list (N * prog a)),
domain (fromAList (compile code0)) = domain (fromAList code0).
Proof.
intros code0; rewrite !sptree.domain_fromAList.
change (MAP fst (compile code0)) with (MAP FST (compile code0)).
rewrite MAP_FST_compile; reflexivity.
Qed.

End StackRawcall.
Section Defs.
Context {a : N} {c ffi_t : Type}.

Definition state_rel (i : spt N) (s t : state a c ffi_t) : Prop :=
exists c0,
domain c0 = domain (code s) /\
t = set_code c0 s /\
state_ok i (code s) /\
forall n b, lookup n (code s) = SOME b ->
exists i, state_ok i (code s) /\ lookup n c0 = SOME (comp_top i b).
Implicit Types s t : state a c ffi_t.
Lemma state_rel_inv i s t :
state_rel i s t -> exists c0, t = set_code c0 s /\ state_rel i s (set_code c0 s).
Proof. intros H; pose proof H as (c0 & _ & -> & _); exists c0; split; [reflexivity|exact H]. Qed.

Lemma state_rel_same_code i s s1 c0 :
state_rel i s (set_code c0 s) -> code s1 = code s -> state_rel i s1 (set_code c0 s1).
Proof.
intros (c1 & D & E & O & L) Ec.
assert (c1 = c0) as -> by (apply (f_equal code) in E; exact (eq_sym E)).
exists c0; rewrite Ec; repeat split; auto.
Qed.

Lemma simple_comp i (p : prog a) : simple p = true -> comp i p = p /\ comp_top i p = p.
Proof. destruct p; intros H; try discriminate H; split; reflexivity. Qed.

Lemma state_rel_reindex i i' s t : state_rel i s t -> state_ok i' (code s) -> state_rel i' s t.
Proof. intros (c1 & D & E & O & L) O'; exists c1; repeat split; auto. Qed.
Lemma find_code_rel i s cd dest (regs0 : fmap N (word_loc a)) b :
state_rel i s (set_code cd s) -> find_code dest regs0 (code s) = SOME b ->
exists i', state_ok i' (code s) /\ find_code dest regs0 cd = SOME (comp_top i' b).
Proof.
intros (c1 & D & Ec1 & O & L) H. apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct dest as [l|r]; cbn [find_code] in H |- *.
- exact (L _ _ H).
- destruct (FLOOKUP regs0 r) as [[w|l n]|]; try discriminate H.
destruct (n =? 0); [exact (L _ _ H)|discriminate H].
Qed.

End Defs.
End Qcr1.

Module QbqT.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.

 
Definition C:N:=64.
Definition rates3:Type:=(N*N*N)%type.
Definition charge (z:rates3) (r e:N) :=
N.max (snd z) (N.max (fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Definition levy(i:N):N:=if i=?151 then 11 else if i=?154 then 17 else if i=?206 then 5 else if i=?224 then 1 else if i=?661 then 5 else 0.
Section Segments.
Variable loop_charge:N.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee (p:wordLang.prog a)(ret raise cont br post:N):N:=
match p with
| wordLang.Seq l r=>fee l ret raise cont br (fee r ret raise cont br post)
| wordLang.If _ _ _ l r=>N.max (fee l ret raise cont br post)(fee r ret raise cont br post)
| wordLang.Loop _ b _=>loop_charge+fee b ret raise 0 post 0
| wordLang.Call None d _ _=>charge (extra d) ret raise
| wordLang.Call (Some (_,(_, (q,_)))) d _ h=>charge (extra d) (fee q ret raise cont br post) (match h with None=>raise|Some (_, (t,_))=>fee t ret raise cont br post end)
| wordLang.Tick=>post-1
| wordLang.Raise _ => raise+2
| wordLang.ShareInst _ _ _=>post+ 2
| wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret
| _=>post end.

Fixpoint checked (p:wordLang.prog a)(r e c b k:N):bool:=
match p with
|wordLang.Seq x y=>checked x r e c b (fee y r e c b k)&& checked y r e c b k
|wordLang.If _ _ _ x y=>checked x r e c b k && checked y r e c b k
|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v+loop_charge-1 in
(fee x r e l k l<=?v)&& checked x r e l k l
|wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>checked q r e c b k && match h with None=>true|Some (_, (t,_))=>checked t r e c b k end
|_=>true end.
Fixpoint supported (p:wordLang.prog a) : bool :=
match p with
| wordLang.Break n|wordLang.Continue n=>n=?0
| wordLang.Call _ None _ _=>false
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>supported q && match h with None=>true|Some (_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match primitive_price p with Some _=>true|None=>false end end.
End Segments.

Import QaRq.

Definition local(i:N):=if i=?156 then 2 else 0.
Definition pair {a} x i (p:wordLang.prog a):=let f:=fee (local i) x p in let k:=2*levy i in (k+f C 0 0 0 0,k+f 0 C 0 0 0,k+f 0 0 0 0 0).
Definition improve (a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a (fst t) (snd(snd t))))QaRq.measured_words) in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0) end|None=>(8192,8192,8192) end.
Fixpoint rates (n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) | Datatypes.S k=>improve (rates k) end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a (fst t) (snd(snd t))))QaRq.measured_words).
Definition premium (d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0) end|None=>(8192,8192,8192) end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t) in supported p && (bool_decide(pair premium (fst t) p = premium(Some(fst t)))) &&
checked (local(fst t)) premium p C 0 0 0 0 && checked (local(fst t)) premium p 0 C 0 0 0 && checked (local(fst t)) premium p 0 0 0 0 0.
Lemma word_checked:List.forallb word_ok QaRq.measured_words=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque final_table.
End QbqT.

Module QbeS.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.

Import QaRq QbqT.
Fixpoint mark (n:nat) (p:wordLang.prog 64):wordLang.prog 64:=
match p with
|wordLang.Seq x y=>wordLang.Seq (mark n x)(mark n y)
|wordLang.If c r i x y=>wordLang.If c r i (mark n x)(mark n y)
|wordLang.Loop a x b=>wordLang.Loop a (wticks n (mark n x)) b
|wordLang.Call (Some (v,(l,(q,lab)))) d a h=>
wordLang.Call (Some(v,(l,(mark n q,lab)))) d a
(match h with None=>None|Some(j,(t,ls))=>Some(j,(mark n t,ls)) end)
|_=>p end.
Definition rounds (i:N):nat:=if i=?156 then 1%nat else O.
Lemma rounds_price i:local i=2*N.of_nat(rounds i).
Proof. unfold local,rounds;destruct(i=?156);reflexivity. Qed.
Definition tag i p:=wticks (N.to_nat(levy i)) (mark (rounds i) p).
Definition stamped:=List.map(fun '(i,(k,p))=>(i,(k,tag i p))) measured_words.
Definition book:=fromAList stamped.
Lemma book_lookup i k p:lookup i (fromAList measured_words)=Some(k,p) ->
lookup i book=Some(k,tag i p).
Proof.
unfold book,stamped;rewrite !lookup_fromAList;generalize measured_words.
induction l as [|[j [n q]] l IH];[discriminate|].
cbn[List.map ALOOKUP];destruct(decide(j=i))as[->|N];[intros[= -> ->];reflexivity|auto].
Qed.
End QbeS.

Module QaYK.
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
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import QcgH QcgI QcgJ.


Import QaGG QaZ9 QcrQ QaUd QbTW.


Import Qcr1.
Import QbqT QbeS.
Fixpoint inside (p:stackLang.prog 64):stackLang.prog 64:=
match p with
|Seq x y=>Seq(inside x)(inside y)
|If c r i x y=>If c r i (inside x)(inside y)
|Loop x=>Loop(Seq Tick (inside x))
|_=>p end.
Definition deploy (t:N*stackLang.prog 64):=
let '(i,p):=t in (i,match p with
|Seq h b=>Seq h(ticks (N.to_nat(levy i)) (if i=?156 then inside b else b))
|_=>p end).
Definition ds:=List.map deploy QaUd.ds.
Definition raw:=Qcr1.compile ds.
Definition allocated:=stack_alloc.compile (backend.data_conf baselineBackendConfig) raw.
Definition measured_removed:=stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated.
Definition metered:=stack_names.compile guest_names measured_removed.
Lemma raw_eq:Qcr1.compile ds=raw.
Proof. reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile (backend.data_conf baselineBackendConfig) raw=allocated.
Proof. reflexivity. Qed.
Lemma removed_eq:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof. reflexivity. Qed.
Lemma renamed_eq:stack_names.compile guest_names measured_removed=metered.
Proof. reflexivity. Qed.
End QaYK.

Module Qcr2.
Import QaZ9 QaYK.

Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. vm_cast_no_check(eq_refl (emitted StackNames.renamed)). Qed.
End Qcr2.

Module QcIy.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaZ9 QaYK Qcr2.
Definition measured_sections:=MAP prog_to_section metered.
Lemma measured_sections_eq:MAP prog_to_section metered=measured_sections.
Proof. reflexivity. Qed.
Local Opaque measured_sections metered.
Definition guest_labels_checked : labels_ok measured_sections.
Proof. split; vm_compute; reflexivity. Qed.
Lemma guest_calling_convention :
EVERY (fun p => call_args p 10 11 12 13 1) (MAP SND metered).
Proof. vm_compute; reflexivity. Qed.
Lemma guest_entry_pc : loc_to_pc 0 0 measured_sections = Some 0.
Proof. vm_compute; reflexivity. Qed.

Lemma installed_renamed {c F} (s:labSem.state 64 c F) co save regs0 :
labSem.code s=measured_sections ->
ptr_reg s=10 -> len_reg s=11 -> ptr2_reg s=12 -> len2_reg s=13 -> link_reg s=1 ->
~failed s -> (forall i, FST(SND(co i))=[]) ->
labSem.compile_oracle s=(fun i=>let '(cfg,(ps,_)):=co i in (cfg,MAP prog_to_section ps)) ->
~ (link_reg s IN save) ->
(forall k i n,k IN save -> io_regs s n i k=None) ->
(forall k n,k IN save -> cc_regs s n k=None) ->
(forall x,x IN mem_domain s -> w2n x MOD 8=0) ->
(forall x,x IN shared_mem_domain s -> w2n x MOD 8=0) ->
state_rel (make_init (fromAList metered) co regs0 save s) s.
Proof.
intros cod ptr len ptr2 len2 link ok empty oracle saved io cc md sd. apply state_rel_make_init.
split.
- intros n p H; rewrite lookup_fromAList in H. split.
+ rewrite ptr,len,ptr2,len2,link. pose proof guest_calling_convention as A.
apply EVERY_Forall in A. rewrite Forall_map, Forall_forall in A. exact (A _ (ALOOKUP_In _ _ _ H)).
+ rewrite cod,<-measured_sections_eq. apply code_installed_prog_to_section. split; [rewrite measured_sections_eq;exact guest_labels_checked|exact H].
- repeat match goal with |- _ /\ _ => split end;try assumption;try (rewrite link,len;discriminate); try (rewrite link,ptr;discriminate);
try (rewrite link,len2;discriminate);try (rewrite link,ptr2;discriminate).
+ intros i. destruct (co i) as [cfg [ps bs]] eqn:E. specialize (empty i);rewrite E in empty;cbn in empty;subst ps;split;reflexivity.
+ rewrite domain_fromAList,cod,<-measured_sections_eq,MAP_prog_to_section_Section_num.
apply set_ext;intros n;apply MEM_set.
+ rewrite cod;exact (proj1 (labels_ok_imp _ guest_labels_checked)).
+ unfold good_dimindex;vm_compute;auto.
Qed.
End QcIy.

Module Qb66.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (mem_load_byte_aux, mem_store_byte_aux, write_bytearray, mem_load_32,
mem_store_32, buffer, position, buffer_buffer, space_left).
Import ByteBits.
Open Scope N_scope.

Import Galette.cakeml.compiler.backend.proofs.lab_to_targetProof.semantics_compile.

 
Import QbJG QbJH.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbJF.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaI8 QaNM Qa9N Qb7w Qo0.
Import LabPrice Qbq1 QbE7 Qb7v QbJE QaOI.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import QbpQ Qa6a QbRC QcCt Qc5Q QcIy QaZ9 QaYK Qcr2.
Definition guest_lab_start input ms :=
align_dm (align_sdm (make_init (machineConfig baselineSubmission) (sourceFfi input) bootstrapEndpoint
(packedWordMemory installedMemory) baselineDataDomain submissionSharedDomain ms measured_sections (lab_to_target.compile ac)
(get_pc riscvTarget ms+n2w (LENGTH nativeCode))%w 3788 (fun _=>(guest_target_config,[])))).

Lemma filtered_same:filter_skip measured_sections=filter_skip Sections.sections.
Proof. rewrite <- Sections.sections_eq. exact erased. Qed.


 
Theorem weighted_run_halts cost input ms ticks out u : guest_covered cost=true ->
target_state_rel riscvTarget bootstrapEndpoint ms ->
labSem.evaluate(labSem.set_clock ticks (guest_lab_start input ms))=(Halt out,u) ->
native_halts input ms (lab_weight cost (labSem.set_clock ticks (guest_lab_start input ms))).
Proof.
intros checked R run.
set (mc:=machineConfig baselineSubmission).
pose proof (baseline_pan_installed ms R) as installed. unfold pan_to_targetProof.pan_installed in installed;cbn beta iota zeta in installed.
destruct installed as (ast & mem & ptr & dm & sdm & Hp & Hgis & Hshared & A2 & A4 & Ab & le & room & disj & B0 & B1 & B2 & B3 & B4 & bits & names & meta).
destruct (meta baselineFirst baseline_mmio_min_index) as (map_ok & mmio & size).
destruct target_config_binding as (_ & F & Sh).
assert (pos:lab_to_target.pos guest_target_config=LENGTH nativeCode).
{ pose proof (backendProof.compile_lab_LENGTH ac baseline_lab_config (filter_skip Sections.sections) nativeCode guest_target_config guest_lab_compilation) as P.
change (lab_to_target.pos baseline_lab_config) with 0 in P. rewrite N.add_0_r in P;exact P. }
assert (oracle:init_defs.compiler_oracle_ok (fun _=>(guest_target_config,[])) (labels guest_target_config) (LENGTH nativeCode) ac (targetSem.ffi_names mc)).
{ split;[intros;split;[apply pan_to_targetProof.lab_good_code_nil|intros p op re aa inst len;discriminate]|].
exact (conj eq_refl (conj pos F)). }
destruct (weighted_aligned_entry cost mc Sections.sections (fun _=>(guest_target_config,[]))
baseline_lab_config guest_target_config ac nativeCode ms 3788 bootstrapEndpoint (packedWordMemory installedMemory)
baselineDataDomain submissionSharedDomain baselineFirst (sourceFfi input)
ltac:(split;[unfold mc;rewrite baselineSubmission_machine_config;apply challenge_machine_configuration|];
split;[intros;exact oracle|];split;[exact guest_native_code_good|];split;[reflexivity|];
split;[reflexivity|];split;[reflexivity|];split;[exact guest_lab_compilation|];split;[exact F|];
split;[exact (baseline_good_init_state ms R)|];split;[rewrite Sh;exact map_ok|];
split;[rewrite Sh;exact mmio|];split;[right;exact guest_no_install|];split;[exact baseline_mmio_min_index|];
split;[exact size|];intros ffis Eq;discriminate Eq)
measured_sections filtered_same ticks out u run) as (layout & labs & check & machine & tie & v & halt & trace & light).
match type of machine with state_rel (_,(_,(_,?pc))) ?s ?a _ => set (st:=s) in *; set (p:=pc) in *; set (aa:=a) in * end.
pose proof (check_layout_covers cost _ _ (sr_code_similar (proj1 (state_rel_iff _ _ _ _ _ _ _) machine))
(guest_covered_layout cost layout labs checked check)) as covered.
destruct (weighted_layout_bound cost p layout labs _ covered (labSem.set_clock ticks st) (Halt out) v eq_refl halt
ltac:(discriminate) mc aa ms eq_refl
(oracle_tie_clock _ _ _ _ tie) (state_rel_clock _ _ _ _ _ machine)) as (steps & ms' & B & done_).
exists steps,out,ms',(labSem.ffi v). split;[|exact done_].
eapply N.le_trans;[exact B|exact light].
Qed.
End Qb66.

Module QcIz.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaZ9 QaYK Qcr2 QcIy Qb66.
Local Opaque metered measured_sections.
Definition named_start input ms :=
stack_to_labProof.make_init (fromAList metered) stack_oracle (MAP (stack_names.find_name guest_names) [2;3;4]) guest_saved (guest_lab_start input ms).
Lemma named_start_related input ms : stack_to_labProof.state_rel (named_start input ms) (guest_lab_start input ms).
Proof.
apply installed_renamed; try reflexivity;try discriminate.
- change (~(1 IN guest_saved)). unfold guest_saved;rewrite <-MEM_set;discriminate.
- intros k i n H. apply targetProps.target_io_regs_callee_saved,MEM_set,H.
- intros k n H. apply targetProps.target_cc_regs_callee_saved,MEM_set,H.
- intros x H. exact (@backendProof.byte_aligned_MOD 64 (or_intror eq_refl) x (proj2 H)).
- intros x H. exact (@backendProof.byte_aligned_MOD 64 (or_intror eq_refl) x (proj2 H)).
Qed.
Lemma named_entry_location input ms : loc_to_pc 0 0 (labSem.code (guest_lab_start input ms))=Some(pc (guest_lab_start input ms)).
Proof. exact guest_entry_pc. Qed.
End QcIz.

Module QdKH.
Import Base.
Import alist sptree.
Import ZArith.
Import Qa0c Qa5j QbE0 Qbd8 QbXc Qb4l QbH0.
Import QaYK.
Open Scope Z_scope.

 
Definition guest_wdata : table_data := mk_data [
(0%N,body (Some (-51568)) (Some (-1141)) (Some 176),None);
(1%N,body None None (Some 4),None);
(2%N,body None None (Some 4),None);
(4%N,body (Some 8) None (Some 11),None);
(5%N,body None (Some 9) None,None);
(6%N,body (Some 16) None None,None);
(64%N,body (Some (-51643)) (Some (-1216)) (Some 101),None);
(65%N,body (Some (-51731)) (Some (-1304)) (Some 13),None);
(66%N,body None (Some (-416)) (Some 12),None);
(67%N,body (Some 24) None None,None);
(68%N,body (Some (-430)) (Some (-716)) (Some 7),None);
(69%N,body (Some 5) None None,None);
(70%N,body (Some 7) None None,None);
(71%N,body (Some (-437)) (Some (-721)) (Some 7),None);
(72%N,body (Some 5) None None,None);
(73%N,body (Some 7) None None,None);
(74%N,body (Some (-438)) (Some (-721)) (Some 7),None);
(75%N,body (Some 5) None None,None);
(76%N,body (Some 7) None None,None);
(77%N,body (Some (-925)) None None,None);
(78%N,body (Some (-926)) None None,None);
(79%N,body (Some (-338)) None None,None);
(80%N,body (Some (-343)) None None,None);
(81%N,body (Some 14) None None,None);
(82%N,body (Some 30) None None,None);
(83%N,body (Some 14) None None,None);
(84%N,body (Some 38) None None,None);
(85%N,body (Some (-191)) None None,None);
(86%N,body (Some 12) None None,None);
(87%N,body (Some (-384)) None (Some 15),None);
(88%N,body (Some 12) None None,None);
(89%N,body (Some (-273)) None (Some 7),None);
(90%N,body (Some (-1321)) (Some (-842)) (Some 7),None);
(91%N,body (Some (-347)) None (Some (-222)),None);
(92%N,body (Some (-115)) None None,None);
(93%N,body (Some (-115)) None None,None);
(94%N,body (Some (-338)) (Some (-725)) (Some 7),None);
(95%N,body (Some (-540)) (Some (-925)) (Some 13),None);
(96%N,body (Some (-541)) (Some (-925)) (Some 13),None);
(97%N,body (Some (-344)) None None,None);
(98%N,body (Some (-221)) (Some (-1026)) (Some 7),None);
(99%N,body (Some 4) None None,None);
(100%N,body (Some 1) None None,None);
(101%N,body (Some (-111)) None None,None);
(102%N,body (Some (-110)) None None,None);
(103%N,body (Some (-114)) None None,None);
(104%N,body (Some (-108)) None (Some 7),None);
(105%N,body (Some (-106)) None None,Some (body (Some (-106)) None None));
(106%N,body (Some (-229)) None None,None);
(107%N,body (Some (-333)) None None,None);
(108%N,body (Some (-229)) None None,None);
(109%N,body (Some (-333)) None None,None);
(110%N,body (Some (-530)) None (Some 21),None);
(111%N,body (Some 5) None None,None);
(112%N,body (Some 5) None None,Some (body (Some 5) None None));
(113%N,body (Some 5) None None,Some (body (Some 5) None None));
(114%N,body (Some 5) None None,None);
(115%N,body (Some 28) None None,None);
(116%N,body (Some 27) None None,Some (body (Some 27) None None));
(117%N,body (Some 31) None None,Some (body (Some 31) None None));
(118%N,body (Some 35) None None,Some (body (Some 35) None None));
(119%N,body (Some 61) None None,None);
(120%N,body (Some (-248)) None (Some 7),None);
(121%N,body (Some (-1931)) None (Some 22),None);
(122%N,body (Some (-1117)) None None,None);
(123%N,body (Some (-343)) None None,None);
(124%N,body (Some 49) None None,None);
(125%N,body (Some 18) None None,Some (body (Some 18) None None));
(126%N,body (Some (-341)) None None,None);
(127%N,body (Some (-444)) None (Some 7),None);
(128%N,body (Some (-1778)) None (Some 34),Some (body (Some (-1781)) None (Some 31)));
(129%N,body (Some (-91)) (Some (-1896)) (Some 7),None);
(130%N,body (Some (-293)) (Some (-2096)) (Some 13),None);
(131%N,body (Some (-291)) (Some (-2096)) (Some 13),Some (body (Some (-294)) (Some (-2099)) (Some 10)));
(132%N,body (Some (-195)) None None,None);
(133%N,body (Some (-99)) (Some (-3300)) (Some 7),None);
(134%N,body (Some (-99)) (Some (-3300)) (Some 7),None);
(135%N,body (Some (-99)) (Some (-2711)) (Some 7),None);
(136%N,body (Some (-99)) (Some (-2776)) (Some 7),None);
(137%N,body (Some (-1371)) None None,Some (body (Some (-1371)) None None));
(138%N,body (Some (-1686)) None (Some 7),None);
(139%N,body (Some (-1887)) None (Some 13),None);
(140%N,body (Some (-2197)) None (Some 37),None);
(141%N,body (Some (-106)) None None,None);
(142%N,body (Some (-106)) None None,None);
(143%N,body (Some (-216)) None (Some 7),None);
(144%N,body (Some (-105)) None (Some 7),None);
(145%N,body (Some (-108)) None (Some 7),None);
(146%N,body (Some (-911)) None (Some 7),Some (body (Some (-914)) None (Some (-442))));
(147%N,body (Some (-767)) None (Some 7),None);
(148%N,body (Some (-2427)) None (Some 18),None);
(149%N,body (Some (-1260)) (Some (-916)) (Some 14),None);
(150%N,body (Some 45) None None,None);
(151%N,body (Some 333) None (Some 7),None);
(152%N,body (Some (-338)) None (Some 7),None);
(153%N,body (Some (-3967)) None (Some 21),None);
(154%N,body (Some 395) None (Some 7),None);
(155%N,body (Some (-1706)) (Some (-916)) (Some 14),None);
(156%N,body (Some (-346)) None (Some 7),None);
(157%N,body (Some (-1127)) None (Some 7),None);
(158%N,body (Some (-5252)) None (Some 24),None);
(159%N,body None (Some (-105)) None,None);
(160%N,body (Some (-916)) (Some (-755)) (Some 7),None);
(161%N,body (Some (-335)) (Some (-413)) (Some 7),None);
(162%N,body (Some (-767)) (Some (-612)) (Some 14),None);
(163%N,body (Some (-335)) (Some (-413)) (Some 7),None);
(164%N,body (Some (-334)) (Some (-938)) (Some 7),None);
(165%N,body (Some (-938)) (Some (-1333)) (Some 15),None);
(166%N,body (Some (-766)) (Some (-612)) (Some 14),None);
(167%N,body (Some (-337)) (Some (-1030)) (Some 7),None);
(168%N,body (Some (-107)) (Some (-1529)) (Some 7),None);
(169%N,body (Some (-1520)) (Some (-1229)) (Some 15),None);
(170%N,body (Some (-1143)) (Some (-415)) (Some 7),None);
(171%N,body (Some (-1138)) (Some (-757)) (Some 7),None);
(172%N,body (Some (-346)) None None,None);
(173%N,body (Some (-346)) None None,None);
(174%N,body (Some (-107)) None (Some 7),None);
(175%N,body (Some (-108)) None (Some 7),None);
(176%N,body (Some (-222)) None (Some 7),None);
(177%N,body (Some (-107)) None (Some 7),None);
(178%N,body (Some (-221)) None (Some (-107)),None);
(179%N,body (Some (-451)) None (Some 7),None);
(180%N,body (Some (-224)) None (Some (-109)),None);
(181%N,body (Some (-108)) None (Some 7),None);
(182%N,body (Some (-2729)) (Some (-911)) (Some 17),None);
(183%N,body (Some (-2761)) (Some (-916)) (Some 17),None);
(184%N,body (Some (-346)) None None,None);
(185%N,body (Some (-343)) None None,None);
(186%N,body (Some (-655)) None (Some 15),None);
(187%N,body (Some (-656)) None (Some 15),None);
(188%N,body (Some (-102)) (Some (-1444)) (Some 7),None);
(189%N,body (Some (-1400)) (Some (-1640)) (Some 16),None);
(190%N,body (Some (-287)) (Some (-1640)) (Some 15),None);
(191%N,body (Some (-5248)) (Some (-902)) (Some 25),None);
(192%N,body (Some (-1401)) (Some (-2489)) (Some 20),None);
(193%N,body (Some (-650)) None (Some 19),None);
(194%N,body (Some (-336)) None (Some 7),None);
(195%N,body (Some 2) None None,None);
(196%N,body (Some 2) None None,None);
(197%N,body (Some (-108)) None None,None);
(198%N,body (Some (-964)) (Some (-904)) (Some 23),None);
(199%N,body (Some (-7024)) (Some (-909)) (Some 20),None);
(200%N,body (Some (-7056)) (Some (-914)) (Some 20),None);
(201%N,body (Some 2) None None,None);
(202%N,body (Some (-366)) None (Some 13),None);
(203%N,body (Some (-822)) None (Some 21),None);
(204%N,body (Some (-416)) None (Some 17),None);
(205%N,body (Some (-606)) None (Some 26),Some (body (Some (-609)) None (Some 23)));
(206%N,body (Some 564) None (Some 433),None);
(207%N,body (Some 729) None (Some 601),None);
(208%N,body (Some (-320)) None (Some 190),None);
(209%N,body (Some (-427)) None (Some 83),None);
(210%N,body (Some (-407)) None (Some 21),None);
(211%N,body (Some (-99)) None (Some 7),None);
(212%N,body (Some (-806)) None (Some 25),None);
(213%N,body (Some (-514)) None (Some (-86)),None);
(214%N,body (Some (-426)) None (Some 84),None);
(215%N,body (Some (-201)) (Some (-2878)) (Some (-95)),None);
(216%N,body (Some (-201)) (Some (-2813)) (Some (-95)),None);
(217%N,body (Some (-320)) (Some (-3387)) (Some 7),None);
(218%N,body (Some (-422)) (Some (-3489)) (Some (-95)),None);
(219%N,body (Some (-509)) None (Some (-81)),None);
(220%N,body (Some 28) None None,None);
(221%N,body (Some 20) None None,None);
(222%N,body (Some (-221)) None None,None);
(223%N,body (Some (-416)) None (Some 23),None);
(224%N,body (Some (-516)) None (Some 1077),None);
(225%N,body (Some 736) None (Some 2325),None);
(226%N,body (Some (-2379)) None (Some 26),None);
(227%N,body (Some (-4325)) (Some (-5532)) (Some 42),None);
(228%N,body (Some 204) None (Some 400),None);
(229%N,body (Some 650) None (Some 1447),None);
(230%N,body (Some (-382)) None (Some 29),None);
(231%N,body (Some (-408)) (Some (-3478)) (Some 28),None);
(232%N,body (Some (-7623)) (Some (-1117)) (Some 15),None);
(233%N,body (Some (-223)) (Some (-1325)) (Some 7),None);
(234%N,body (Some 161) (Some (-1145)) (Some 7),None);
(235%N,body (Some (-2652)) (Some (-2763)) (Some 18),None);
(236%N,body (Some (-1514)) None (Some 23),None);
(237%N,body (Some (-4614)) (Some (-1117)) (Some 16),None);
(238%N,body (Some (-6536)) (Some (-1313)) (Some 16),None);
(239%N,body (Some (-10226)) (Some (-1302)) (Some 16),None);
(240%N,body (Some (-7142)) (Some (-1115)) (Some 16),None);
(241%N,body (Some (-2883)) (Some (-908)) (Some 20),None);
(242%N,body (Some (-2369)) (Some (-1535)) (Some 7),None);
(243%N,body (Some (-8064)) (Some (-1303)) (Some 17),None);
(244%N,body (Some (-2256)) None (Some 18),None);
(245%N,body None (Some (-105)) None,None);
(246%N,body (Some (-107)) None (Some 6),None);
(247%N,body (Some (-1240)) None (Some 14),None);
(248%N,body (Some (-222)) (Some (-765)) (Some 7),None);
(249%N,body (Some (-19328)) (Some (-966)) (Some 13),None);
(250%N,body (Some (-108)) (Some (-1000)) (Some 7),None);
(251%N,body (Some (-106)) (Some (-646)) (Some 7),None);
(252%N,body (Some (-1001)) (Some (-925)) (Some 14),None);
(253%N,body (Some (-2567)) (Some (-417)) (Some 7),None);
(254%N,body (Some (-7459)) (Some (-415)) (Some 7),None);
(255%N,body (Some (-648)) (Some (-838)) (Some 17),None);
(256%N,body (Some (-17254)) (Some (-416)) (Some 7),Some (body (Some (-17257)) (Some (-419)) (Some (-101))));
(257%N,body (Some (-13852)) (Some (-1117)) (Some 15),None);
(258%N,body (Some (-4575)) (Some (-2960)) (Some 15),None);
(259%N,body (Some (-72241)) (Some (-1115)) (Some 17),None);
(260%N,body (Some (-15093)) (Some (-1117)) (Some 15),None);
(261%N,body (Some (-11503)) (Some (-1117)) (Some 15),None);
(262%N,body (Some (-11615)) (Some (-1117)) (Some 15),None);
(263%N,body (Some (-12632)) (Some (-1117)) (Some 15),None);
(264%N,body (Some (-9042)) (Some (-1117)) (Some 15),None);
(265%N,body (Some (-8109)) (Some (-1104)) (Some 18),None);
(266%N,body (Some (-49938)) (Some (-1117)) (Some 15),None);
(267%N,body (Some (-134353)) (Some (-1117)) (Some 15),None);
(268%N,body (Some (-1700)) None (Some 19),None);
(269%N,body (Some (-1225)) (Some (-607)) (Some 18),None);
(270%N,body (Some (-2004)) (Some (-802)) (Some 16),None);
(271%N,body (Some (-2780)) (Some (-808)) (Some 13),None);
(272%N,body (Some (-998)) (Some (-607)) (Some 18),None);
(273%N,body (Some (-765)) (Some (-609)) (Some 17),None);
(274%N,body (Some (-43089)) (Some (-813)) (Some 13),None);
(275%N,body (Some (-4084)) (Some (-1107)) (Some 18),None);
(276%N,body (Some (-17667)) (Some (-913)) (Some 16),None);
(277%N,body (Some (-23732)) (Some (-1313)) (Some 15),None);
(278%N,body (Some (-2184)) (Some (-215)) (Some 7),None);
(279%N,body (Some (-2151)) (Some (-3952)) (Some 17),None);
(280%N,body (Some (-2349)) (Some (-4148)) (Some 17),None);
(281%N,body (Some (-101)) (Some (-4566)) (Some 7),None);
(282%N,body (Some (-850)) (Some (-1118)) (Some 18),None);
(283%N,body (Some (-1381)) (Some (-1257)) (Some 20),None);
(284%N,body (Some (-105)) (Some (-1145)) (Some 7),None);
(285%N,body (Some (-37117)) (Some (-214)) (Some 7),None);
(286%N,body None (Some (-105)) None,None);
(287%N,body (Some (-14076)) (Some (-916)) (Some 14),None);
(288%N,body (Some (-696)) None None,None);
(289%N,body (Some (-1968)) (Some (-415)) (Some 7),None);
(290%N,body (Some (-569)) None None,None);
(291%N,body (Some (-653)) None (Some 19),None);
(292%N,body (Some (-2886)) (Some (-909)) (Some 19),None);
(293%N,body (Some (-3617)) (Some (-1450)) (Some 7),None);
(294%N,body (Some (-969)) None (Some 13),None);
(295%N,body (Some (-618)) (Some (-912)) (Some 16),None);
(296%N,body (Some (-603)) (Some (-906)) (Some 19),Some (body (Some (-606)) (Some (-909)) (Some 16)));
(297%N,body (Some (-607)) (Some (-908)) (Some 18),Some (body (Some (-610)) (Some (-911)) (Some 15)));
(298%N,body (Some (-1762)) (Some (-916)) (Some 14),None);
(299%N,body (Some 11) None None,None);
(300%N,body (Some (-747)) (Some (-591)) (Some 24),None);
(301%N,body (Some (-1187)) (Some (-801)) (Some 23),None);
(302%N,body (Some (-326)) (Some (-1210)) (Some 7),None);
(303%N,body (Some (-529)) (Some (-1405)) (Some 14),None);
(304%N,body (Some (-1129)) (Some (-1798)) (Some 16),None);
(305%N,body (Some (-644)) (Some (-2359)) (Some 22),None);
(306%N,body (Some (-334)) (Some (-636)) (Some 7),Some (body (Some (-337)) (Some (-639)) (Some (-325))));
(307%N,body (Some (-1337)) (Some (-1639)) (Some 21),None);
(308%N,body (Some (-623)) (Some (-910)) (Some 17),Some (body (Some (-626)) (Some (-913)) (Some 14)));
(309%N,body (Some (-1585)) (Some (-1872)) (Some 14),None);
(310%N,body (Some (-1760)) (Some (-1144)) (Some 7),None);
(311%N,body (Some (-2893)) (Some (-1538)) (Some 16),None);
(312%N,body (Some (-2398)) (Some (-1099)) (Some 21),None);
(313%N,body (Some (-741)) (Some (-2360)) (Some 7),None);
(314%N,body (Some (-2620)) (Some (-1096)) (Some 24),None);
(315%N,body (Some (-330)) (Some (-731)) (Some 7),None);
(316%N,body (Some (-1142)) (Some (-872)) (Some 7),None);
(317%N,body (Some (-108)) (Some (-875)) (Some 7),None);
(318%N,body (Some (-672)) (Some (-742)) (Some 7),None);
(319%N,body (Some (-1270)) (Some (-1133)) (Some 17),None);
(320%N,body (Some (-2943)) (Some (-1339)) (Some 16),None);
(321%N,body (Some (-214)) (Some (-1017)) (Some 7),None);
(322%N,body (Some (-2915)) (Some (-1182)) (Some 7),None);
(323%N,body (Some (-112)) None None,None);
(324%N,body (Some (-1805)) (Some (-1123)) (Some 14),None);
(325%N,body (Some (-107)) (Some (-648)) (Some 7),None);
(326%N,body (Some (-796)) None (Some (-338)),None);
(327%N,body (Some (-108)) (Some (-880)) (Some 7),None);
(328%N,body (Some (-108)) (Some (-649)) (Some 7),None);
(329%N,body (Some (-106)) (Some (-880)) (Some 7),None);
(330%N,body (Some (-108)) (Some (-1078)) (Some 7),None);
(331%N,body (Some (-1236)) (Some (-1508)) (Some 7),None);
(332%N,body (Some (-3014)) (Some (-1309)) (Some 16),None);
(333%N,body (Some (-8182)) (Some (-798)) (Some 26),None);
(334%N,body (Some (-3798)) None (Some 26),None);
(335%N,body (Some (-1225)) (Some (-607)) (Some 18),None);
(336%N,body (Some (-2689)) (Some (-807)) (Some 13),None);
(337%N,body (Some (-2000)) (Some (-799)) (Some 17),None);
(338%N,body (Some (-765)) (Some (-609)) (Some 17),None);
(339%N,body (Some (-998)) (Some (-607)) (Some 18),None);
(340%N,body (Some (-881)) (Some (-609)) (Some 17),None);
(341%N,body (Some (-765)) (Some (-609)) (Some 17),None);
(342%N,body (Some (-2697)) (Some (-1428)) (Some 15),None);
(343%N,body (Some (-2702)) (Some (-1428)) (Some 15),None);
(344%N,body (Some (-2697)) (Some (-1428)) (Some 15),None);
(345%N,body (Some (-28771)) (Some (-215)) (Some 7),None);
(346%N,body (Some (-28975)) (Some (-413)) (Some 13),None);
(347%N,body (Some 2) None None,None);
(348%N,body (Some 6) None None,None);
(349%N,body (Some 2) None None,None);
(350%N,body (Some 6) None None,None);
(351%N,body (Some 4) None None,None);
(352%N,body (Some 6) None None,None);
(353%N,body (Some 6) None None,None);
(354%N,body (Some (-112)) None None,None);
(355%N,body (Some 2) None None,None);
(356%N,body (Some 3) None None,None);
(357%N,body (Some (-4084)) (Some (-1107)) (Some 18),None);
(358%N,body (Some (-2202)) None (Some 14),None);
(359%N,body (Some (-111)) None (Some (-339)),None);
(360%N,body (Some (-337)) None (Some 7),None);
(361%N,body (Some (-1302)) None (Some 18),None);
(362%N,body (Some (-755)) None (Some 24),None);
(363%N,body (Some (-7829)) None (Some 19),None);
(364%N,body (Some (-337)) None (Some 7),None);
(365%N,body (Some (-1302)) (Some (-10947)) (Some 18),None);
(366%N,body (Some (-1067)) None (Some 17),None);
(367%N,body (Some (-18495)) (Some (-2189)) (Some 16),None);
(368%N,body (Some (-18609)) (Some (-2303)) (Some (-98)),None);
(369%N,body (Some (-5451)) None (Some 17),None);
(370%N,body (Some (-24554)) (Some (-2583)) (Some 17),None);
(371%N,body (Some (-24667)) (Some (-2696)) (Some (-96)),None);
(372%N,body (Some (-24667)) (Some (-2696)) (Some (-96)),None);
(373%N,body (Some (-24667)) (Some (-2696)) (Some (-96)),None);
(374%N,body (Some (-24667)) (Some (-2696)) (Some (-96)),None);
(375%N,body (Some (-24667)) (Some (-2696)) (Some (-96)),None);
(376%N,body (Some (-24667)) (Some (-2696)) (Some (-96)),None);
(377%N,body (Some (-106)) (Some (-1325)) (Some 7),None);
(378%N,body (Some (-4395)) (Some (-509)) (Some 35),None);
(379%N,body (Some (-6469)) (Some (-1113)) (Some 16),None);
(380%N,body (Some (-7623)) (Some (-1117)) (Some 15),None);
(381%N,body (Some (-15853)) (Some (-1430)) (Some 15),None);
(382%N,body (Some (-15532)) (Some (-1111)) (Some 16),None);
(383%N,body (Some (-344)) None None,None);
(384%N,body (Some (-1499)) None (Some 21),None);
(385%N,body (Some (-3860)) (Some (-1916)) (Some 14),None);
(386%N,body (Some (-26786)) (Some (-909)) (Some 18),None);
(387%N,body (Some (-24068)) (Some (-916)) (Some 14),None);
(388%N,body (Some (-4433)) (Some (-1586)) (Some 16),None);
(389%N,body (Some (-970)) (Some (-1819)) (Some 15),None);
(390%N,body (Some 5) None None,None);
(391%N,body (Some (-337)) (Some (-3020)) (Some 7),None);
(392%N,body (Some (-2246)) None (Some 21),None);
(393%N,body (Some (-604)) (Some (-902)) (Some 21),None);
(394%N,body (Some (-797)) (Some (-1093)) (Some 22),None);
(395%N,body (Some (-1760)) (Some (-913)) (Some 16),None);
(396%N,body (Some (-1597)) (Some (-2682)) (Some 20),None);
(397%N,body (Some (-8028)) (Some (-1118)) (Some 14),None);
(398%N,body (Some (-8345)) (Some (-1318)) (Some 13),None);
(399%N,body (Some (-8659)) (Some (-1518)) (Some 13),None);
(400%N,body (Some (-963)) (Some (-3638)) (Some 21),None);
(401%N,body (Some (-9512)) (Some (-1718)) (Some 14),None);
(402%N,body (Some (-647)) (Some (-2159)) (Some 19),None);
(403%N,body (Some (-9518)) (Some (-1719)) (Some 13),None);
(404%N,body (Some (-2568)) (Some (-2681)) (Some 21),None);
(405%N,body (Some (-3001)) (Some (-2882)) (Some 13),None);
(406%N,body (Some (-2568)) (Some (-2681)) (Some 21),None);
(407%N,body (Some (-3001)) (Some (-2882)) (Some 13),None);
(408%N,body (Some (-645)) (Some (-8081)) (Some 21),None);
(409%N,body (Some (-968)) None (Some 14),None);
(410%N,body (Some (-5330)) (Some (-5136)) (Some 15),None);
(411%N,body (Some (-959)) (Some (-5364)) (Some 22),None);
(412%N,body (Some (-3419)) None (Some 13),None);
(413%N,body (Some (-2885)) (Some (-2881)) (Some 13),None);
(414%N,body (Some (-1078)) (Some (-5052)) (Some 20),None);
(415%N,body (Some (-3316)) (Some (-3081)) (Some 14),None);
(416%N,body (Some (-107)) None (Some 7),None);
(417%N,body (Some (-2885)) (Some (-2881)) (Some 13),None);
(418%N,body (Some (-2885)) (Some (-2881)) (Some 13),None);
(419%N,body (Some (-4629)) (Some (-1779)) (Some 20),None);
(420%N,body (Some (-9352)) (Some (-2875)) (Some 19),None);
(421%N,body (Some (-962)) (Some (-3446)) (Some 21),None);
(422%N,body (Some (-6001)) (Some (-3148)) (Some 14),None);
(423%N,body (Some (-5373)) (Some (-1975)) (Some 15),None);
(424%N,body (Some (-11915)) (Some (-3645)) (Some 14),None);
(425%N,body (Some (-1597)) (Some (-2682)) (Some 20),None);
(426%N,body (Some (-4042)) (Some (-3906)) (Some 17),None);
(427%N,body (Some (-22475)) (Some (-3073)) (Some 19),None);
(428%N,body (Some (-10914)) (Some (-3078)) (Some 18),None);
(429%N,body (Some (-10740)) (Some (-3078)) (Some 18),None);
(430%N,body (Some (-10750)) (Some (-3082)) (Some 14),None);
(431%N,body (Some (-17609)) (Some (-910)) (Some 18),None);
(432%N,body (Some (-337)) (Some (-3338)) (Some 7),None);
(433%N,body (Some (-3037)) (Some (-3532)) (Some 20),None);
(434%N,body (Some (-220)) None None,None);
(435%N,body (Some (-1253)) (Some (-911)) (Some 17),None);
(436%N,body (Some (-1269)) (Some (-916)) (Some 17),None);
(437%N,body (Some (-215)) (Some (-1016)) (Some 7),None);
(438%N,body (Some (-9419)) (Some (-1110)) (Some 15),None);
(439%N,body (Some (-966)) (Some (-2006)) (Some 19),None);
(440%N,body (Some (-327)) (Some (-1558)) (Some 7),None);
(441%N,body (Some (-2773)) (Some (-2200)) (Some 19),None);
(442%N,body (Some (-2776)) (Some (-2205)) (Some 14),None);
(443%N,body (Some (-1682)) (Some (-2195)) (Some 18),None);
(444%N,body (Some (-1732)) (Some (-2200)) (Some 16),None);
(445%N,body (Some (-1691)) (Some (-2201)) (Some 16),None);
(446%N,body (Some (-1169)) (Some (-2206)) (Some 13),None);
(447%N,body (Some (-964)) (Some (-3968)) (Some 20),None);
(448%N,body (Some (-1271)) (Some (-4278)) (Some 22),None);
(449%N,body (Some (-2682)) (Some (-4893)) (Some 21),None);
(450%N,body (Some (-3805)) (Some (-6317)) (Some 23),None);
(451%N,body (Some (-336)) None (Some 7),None);
(452%N,body (Some (-960)) None (Some 22),None);
(453%N,body (Some (-963)) None (Some 21),None);
(454%N,body (Some (-675)) (Some (-5742)) (Some 7),None);
(455%N,body (Some (-4126)) (Some (-4618)) (Some 13),None);
(456%N,body (Some (-227)) None None,None);
(457%N,body (Some (-108)) (Some (-1335)) (Some 7),None);
(458%N,body (Some (-1476)) (Some (-1103)) (Some 14),None);
(459%N,body (Some (-18764)) (Some (-1919)) (Some 22),None);
(460%N,body (Some (-4964)) (Some (-1597)) (Some 7),None);
(461%N,body (Some (-1314)) (Some (-1303)) (Some 7),None);
(462%N,body (Some (-110)) None None,None);
(463%N,body (Some (-113)) None None,None);
(464%N,body (Some (-109)) None (Some 7),None);
(465%N,body (Some (-311)) None (Some 13),None);
(466%N,body (Some (-1138)) None (Some 23),None);
(467%N,body (Some (-1112)) None (Some 14),None);
(468%N,body (Some (-112)) None None,None);
(469%N,body (Some (-227)) (Some (-215)) None,None);
(470%N,body (Some (-218)) (Some (-214)) None,None);
(471%N,body (Some (-101)) (Some (-876)) (Some 7),None);
(472%N,body (Some (-290)) None (Some 20),None);
(473%N,body (Some 7) None None,None);
(474%N,body (Some 20) None None,None);
(475%N,body (Some (-215)) (Some (-214)) None,None);
(476%N,body (Some (-437)) (Some (-325)) (Some 7),None);
(477%N,body (Some (-637)) (Some (-522)) (Some 16),None);
(478%N,body (Some (-867)) (Some (-636)) (Some 7),None);
(479%N,body (Some (-774)) None (Some 13),None);
(480%N,body (Some (-404)) None (Some 25),None);
(481%N,body (Some (-705)) None (Some 21),None);
(482%N,body (Some (-108)) (Some (-1480)) (Some 7),None);
(483%N,body (Some (-1661)) (Some (-1337)) (Some 22),None);
(484%N,body (Some (-1357)) None (Some 7),None);
(485%N,body (Some (-2108)) (Some (-914)) (Some 20),None);
(486%N,body (Some (-110)) None None,None);
(487%N,body (Some (-1764)) (Some (-916)) (Some 14),None);
(488%N,body (Some (-1772)) (Some (-921)) (Some 14),None);
(489%N,body (Some (-10566)) (Some (-1328)) (Some 14),None);
(490%N,body (Some 9) None None,None);
(491%N,body (Some 6) None None,None);
(492%N,body (Some (-225)) (Some (-213)) None,None);
(493%N,body (Some (-852)) None (Some 19),None);
(494%N,body (Some (-1597)) (Some (-2682)) (Some 20),None);
(495%N,body (Some (-1169)) None (Some 13),None);
(496%N,body (Some (-224)) (Some (-2996)) (Some 7),None);
(497%N,body (Some (-2284)) (Some (-415)) (Some 13),None);
(498%N,body (Some (-2559)) (Some (-415)) (Some 13),None);
(499%N,body (Some (-2280)) (Some (-415)) (Some 13),None);
(500%N,body (Some (-2604)) (Some (-415)) (Some 13),None);
(501%N,body (Some (-2410)) (Some (-415)) (Some 13),None);
(502%N,body (Some (-2602)) (Some (-415)) (Some 13),None);
(503%N,body (Some (-2410)) (Some (-415)) (Some 13),None);
(504%N,body (Some (-2827)) (Some (-415)) (Some 13),None);
(505%N,body (Some (-2827)) (Some (-415)) (Some 13),None);
(506%N,body (Some (-6601)) (Some (-415)) (Some 13),None);
(507%N,body (Some (-2729)) (Some (-415)) (Some 13),None);
(508%N,body (Some (-2970)) (Some (-415)) (Some 13),None);
(509%N,body (Some (-3074)) (Some (-415)) (Some 13),None);
(510%N,body (Some (-2970)) (Some (-415)) (Some 13),None);
(511%N,body (Some (-3074)) (Some (-415)) (Some 13),None);
(512%N,body (Some (-2847)) (Some (-415)) (Some 13),None);
(513%N,body (Some (-2434)) (Some (-415)) (Some 13),None);
(514%N,body (Some (-2099)) (Some (-415)) (Some 13),None);
(515%N,body (Some (-2099)) (Some (-415)) (Some 13),None);
(516%N,body (Some (-2099)) (Some (-415)) (Some 13),None);
(517%N,body (Some (-1682)) (Some (-415)) (Some 13),None);
(518%N,body (Some (-2930)) (Some (-415)) (Some 13),None);
(519%N,body (Some (-2730)) (Some (-415)) (Some 13),None);
(520%N,body (Some (-2730)) (Some (-415)) (Some 13),None);
(521%N,body (Some (-2840)) (Some (-415)) (Some 13),None);
(522%N,body (Some (-3779)) (Some (-415)) (Some 13),None);
(523%N,body (Some (-12091)) (Some (-415)) (Some 13),None);
(524%N,body (Some (-186)) None (Some 21),None);
(525%N,body (Some (-1382)) (Some (-415)) (Some 13),None);
(526%N,body (Some (-1879)) (Some (-415)) (Some 13),None);
(527%N,body (Some (-1464)) (Some (-414)) (Some 14),None);
(528%N,body (Some (-1464)) (Some (-414)) (Some 14),None);
(529%N,body (Some (-621)) (Some (-414)) (Some 14),None);
(530%N,body (Some (-4167)) (Some (-415)) (Some 13),None);
(531%N,body (Some (-3203)) (Some (-415)) (Some 13),None);
(532%N,body (Some (-4553)) (Some (-415)) (Some 13),None);
(533%N,body (Some (-1464)) (Some (-414)) (Some 14),None);
(534%N,body (Some (-4441)) (Some (-415)) (Some 13),None);
(535%N,body (Some (-1047)) (Some (-415)) (Some 13),None);
(536%N,body (Some (-5203)) (Some (-527)) (Some 7),None);
(537%N,body (Some (-1485)) (Some (-411)) (Some 16),None);
(538%N,body (Some 31) None None,None);
(539%N,body (Some (-1026)) (Some (-411)) (Some 16),None);
(540%N,body (Some (-104)) None None,None);
(541%N,body (Some (-335)) (Some (-560)) None,None);
(542%N,body (Some (-2347)) (Some (-414)) (Some 14),None);
(543%N,body (Some (-1886)) (Some (-414)) (Some 14),None);
(544%N,body (Some (-2464)) (Some (-414)) (Some 14),None);
(545%N,body (Some (-411)) (Some (-1211)) (Some 17),None);
(546%N,body (Some (-10071)) (Some (-414)) (Some 14),None);
(547%N,body (Some (-3309)) None (Some 13),None);
(548%N,body (Some (-4054)) (Some (-5139)) (Some 13),None);
(549%N,body (Some (-11945)) (Some (-415)) (Some 13),None);
(550%N,body (Some (-28764)) (Some (-414)) (Some 13),None);
(551%N,body (Some (-6279)) (Some (-415)) (Some 13),None);
(552%N,body (Some (-7105)) (Some (-414)) (Some 13),None);
(553%N,body (Some (-2584)) (Some (-414)) (Some 14),None);
(554%N,body (Some (-8053)) (Some (-415)) (Some 13),None);
(555%N,body (Some (-2583)) (Some (-414)) (Some 14),None);
(556%N,body (Some (-2584)) (Some (-414)) (Some 14),None);
(557%N,body (Some (-1260)) (Some (-414)) (Some 14),None);
(558%N,body (Some (-5712)) (Some (-415)) (Some 13),None);
(559%N,body (Some (-1463)) (Some (-414)) (Some 14),None);
(560%N,body (Some (-4144)) (Some (-412)) (Some 16),None);
(561%N,body (Some (-4339)) (Some (-604)) (Some 21),None);
(562%N,body (Some (-1464)) (Some (-414)) (Some 14),None);
(563%N,body (Some (-4340)) (Some (-605)) (Some 20),None);
(564%N,body (Some (-1259)) (Some (-414)) (Some 14),None);
(565%N,body (Some (-4055)) (Some (-3081)) (Some 14),None);
(566%N,body (Some (-9311)) (Some (-415)) (Some 13),None);
(567%N,body (Some (-11982)) (Some (-415)) (Some 13),None);
(568%N,body (Some (-1464)) (Some (-414)) (Some 14),None);
(569%N,body (Some (-5015)) (Some (-415)) (Some 13),None);
(570%N,body (Some (-8600)) (Some (-415)) (Some 13),None);
(571%N,body (Some (-4470)) (Some (-414)) (Some 14),None);
(572%N,body (Some 7) None None,None);
(573%N,body (Some (-1468)) (Some (-414)) (Some 14),None);
(574%N,body (Some (-2222)) (Some (-415)) (Some 13),None);
(575%N,body (Some (-4029)) (Some (-414)) (Some 14),None);
(576%N,body (Some (-2647)) (Some (-415)) (Some 13),None);
(577%N,body (Some (-2792)) (Some (-414)) (Some 14),None);
(578%N,body (Some (-1671)) (Some (-414)) (Some 14),None);
(579%N,body (Some (-1671)) (Some (-414)) (Some 14),None);
(580%N,body (Some (-1671)) (Some (-414)) (Some 14),None);
(581%N,body (Some (-1671)) (Some (-414)) (Some 14),None);
(582%N,body (Some (-2590)) (Some (-414)) (Some 14),None);
(583%N,body (Some (-1671)) (Some (-414)) (Some 14),None);
(584%N,body (Some (-12796)) (Some (-1117)) (Some 14),None);
(585%N,body (Some (-416)) (Some (-1455)) (Some 24),None);
(586%N,body (Some (-2762)) (Some (-414)) (Some 14),None);
(587%N,body None (Some (-414)) (Some 14),None);
(588%N,body (Some (-39774)) (Some (-413)) (Some 14),None);
(589%N,body (Some (-426)) None (Some 15),None);
(590%N,body (Some (-449)) (Some (-4130)) (Some 7),None);
(591%N,body (Some (-4687)) (Some (-3280)) (Some 15),None);
(592%N,body (Some (-4391)) (Some (-3076)) (Some 17),None);
(593%N,body (Some (-8344)) (Some (-1098)) (Some 26),None);
(594%N,body (Some (-3856)) (Some (-3190)) (Some 7),None);
(595%N,body (Some (-732)) (Some (-958)) (Some 7),None);
(596%N,body (Some (-12518)) (Some (-1521)) (Some 21),None);
(597%N,body (Some (-397)) None (Some 15),None);
(598%N,body (Some (-447)) (Some (-2348)) (Some 7),None);
(599%N,body (Some (-872)) (Some (-2544)) (Some 16),None);
(600%N,body (Some (-220)) (Some (-3327)) (Some 7),None);
(601%N,body (Some (-3892)) (Some (-726)) (Some 7),None);
(602%N,body (Some (-340)) (Some (-1719)) (Some 7),None);
(603%N,body (Some (-14425)) (Some (-436)) (Some 7),None);
(604%N,body (Some 18) None None,None);
(605%N,body (Some (-4282)) (Some (-1405)) (Some 7),None);
(606%N,body (Some (-14997)) (Some (-214)) (Some 7),None);
(607%N,body (Some (-21277)) (Some (-327)) (Some 7),None);
(608%N,body (Some (-30101)) (Some (-3843)) (Some 15),None);
(609%N,body (Some 23) None None,None);
(610%N,body (Some (-1258)) (Some (-2007)) (Some 15),None);
(611%N,body (Some (-1077)) None (Some 18),None);
(612%N,body (Some (-2111)) (Some (-1079)) (Some 37),None);
(613%N,body (Some (-92)) (Some (-1252)) (Some 7),None);
(614%N,body (Some (-9836)) (Some (-1114)) (Some 17),None);
(615%N,body (Some (-15958)) (Some (-1112)) (Some 19),None);
(616%N,body (Some (-5213)) (Some (-213)) (Some 7),None);
(617%N,body (Some (-24002)) (Some (-413)) (Some 14),None);
(618%N,body (Some (-28871)) (Some (-413)) (Some 14),None);
(619%N,body (Some (-1225)) (Some (-1110)) (Some 40),None);
(620%N,body (Some (-1307)) None (Some 18),None);
(621%N,body (Some (-25853)) (Some (-414)) (Some 14),None);
(622%N,body (Some (-24773)) (Some (-414)) (Some 14),None);
(623%N,body (Some (-21647)) (Some (-414)) (Some 14),None);
(624%N,body (Some (-21652)) (Some (-414)) (Some 14),None);
(625%N,body (Some (-5492)) (Some (-913)) (Some 17),None);
(626%N,body (Some (-105)) (Some (-1144)) (Some 7),None);
(627%N,body (Some (-111)) None None,None);
(628%N,body (Some (-112)) None None,None);
(629%N,body (Some (-111)) None None,None);
(630%N,body (Some (-599)) None (Some 7),None);
(631%N,body (Some (-4734)) None (Some 7),None);
(632%N,body (Some (-105)) (Some (-1144)) (Some 7),None);
(633%N,body (Some 44) None None,None);
(634%N,body (Some (-3141)) None (Some 27),None);
(635%N,body (Some (-694)) None None,None);
(636%N,body (Some (-346)) None None,None);
(637%N,body (Some (-692)) None None,None);
(638%N,body (Some (-441)) None (Some 7),None);
(639%N,body (Some (-1412)) None (Some 21),None);
(640%N,body (Some (-340)) None (Some 7),None);
(641%N,body (Some (-3706)) (Some (-1103)) (Some 21),None);
(642%N,body (Some (-360)) None (Some 14),None);
(643%N,body (Some (-820)) None (Some 22),None);
(644%N,body (Some (-595)) None (Some 32),Some (body (Some (-598)) None (Some 29)));
(645%N,body (Some (-11)) None (Some 1197),None);
(646%N,body (Some (-439)) None (Some 769),None);
(647%N,body (Some (-509)) None (Some (-81)),None);
(648%N,body (Some 28) None None,None);
(649%N,body (Some 20) None None,None);
(650%N,body (Some (-415)) None (Some 24),None);
(651%N,body (Some (-579)) None (Some 172),None);
(652%N,body (Some (-4551)) None (Some 43),None);
(653%N,body (Some (-412)) None (Some 24),None);
(654%N,body (Some (-4353)) None (Some 684),None);
(655%N,body (Some (-401)) (Some (-12583)) (Some 35),None);
(656%N,body (Some (-1153)) (Some (-406)) (Some 22),None);
(657%N,body (Some (-105)) (Some (-1144)) (Some 7),None);
(658%N,body (Some (-756)) None (Some 14),None);
(659%N,body (Some (-820)) None (Some 22),None);
(660%N,body (Some (-415)) None (Some 18),None);
(661%N,body (Some 310) None (Some 927),Some (body (Some 307) None (Some 924)));
(662%N,body (Some 218) None (Some 835),None);
(663%N,body (Some 198) None (Some 815),None);
(664%N,body (Some (-368)) None (Some 249),None);
(665%N,body (Some (-1899)) None (Some 28),None);
(666%N,body (Some (-1410)) None (Some 1253),None);
(667%N,body (Some (-339)) None (Some 7),None);
(668%N,body (Some (-3055)) (Some (-1113)) (Some 17),None);
(669%N,body (Some (-3057)) (Some (-1115)) (Some 16),None);
(670%N,body (Some 12) (Some (-1771)) (Some 821),None);
(671%N,body (Some (-419)) (Some (-1425)) (Some 499),None);
(672%N,body (Some (-337)) None (Some 7),None);
(673%N,body (Some (-337)) None (Some 7),None);
(674%N,body (Some (-338)) None (Some 7),None);
(675%N,body (Some (-337)) None (Some 7),None);
(676%N,body (Some (-456)) None None,None);
(677%N,body (Some (-450)) None None,None);
(678%N,body (Some (-1125)) None (Some 17),None);
(679%N,body (Some (-1095)) None (Some 18),None);
(680%N,body (Some (-3919)) None (Some 18),None);
(681%N,body (Some (-569)) None None,None);
(682%N,body (Some (-16836)) (Some (-1103)) (Some 19),None);
(683%N,body (Some (-1885)) (Some (-2877)) (Some 23),None);
(684%N,body (Some (-10248)) (Some (-1100)) (Some 29),None);
(685%N,body (Some (-7551)) (Some (-1086)) (Some 22),None);
(686%N,body (Some (-1469)) None (Some 18),None);
(687%N,body (Some (-1096)) None (Some 18),None);
(688%N,body (Some (-338)) None (Some 7),None);
(689%N,body (Some (-339)) None (Some 7),None);
(690%N,body (Some (-333)) None (Some 631),None);
(691%N,body (Some (-12310)) (Some (-1116)) (Some 16),None);
(692%N,body (Some (-1632)) (Some (-2942)) (Some 21),None);
(693%N,body (Some (-44361)) (Some (-1114)) (Some 18),None);
(694%N,body (Some (-3265)) (Some (-1338)) (Some 17),None);
(695%N,body (Some (-2729)) None (Some 18),None);
(696%N,body (Some (-6127)) (Some (-7964)) (Some 18),None);
(697%N,body (Some (-1540)) None (Some 26),None);
(698%N,body (Some (-4713)) (Some (-1116)) (Some 16),None);
(699%N,body (Some (-4077)) (Some (-1115)) (Some 16),None);
(700%N,body (Some (-10885)) (Some (-1342)) (Some 16),None);
(701%N,body (Some (-8791)) (Some (-407)) (Some 21),None);
(702%N,body (Some (-8154)) (Some (-406)) (Some 22),None);
(703%N,body (Some (-14260)) (Some (-917)) (Some 22),None);
(704%N,body (Some 7996) (Some (-1142)) (Some 7),None);
(705%N,body (Some (-108)) None None,None);
(706%N,body (Some (-102)) None None,Some (body (Some (-102)) None None));
(707%N,body (Some (-229)) None None,None);
(708%N,body (Some 40) None None,None);
(709%N,body (Some 46) None None,None);
(710%N,body (Some (-390)) None (Some 14),None);
(711%N,body (Some (-270)) None (Some 14),None);
(712%N,body (Some (-407)) None (Some 20),None);
(713%N,body (Some (-500)) None (Some (-96)),None);
(714%N,body (Some (-8749)) None (Some 41),Some (body (Some (-8752)) None (Some 38)));
(715%N,body (Some (-8859)) None (Some (-69)),None);
(716%N,body (Some (-8829)) None (Some (-39)),None);
(717%N,body (Some (-8859)) None (Some (-69)),None);
(718%N,body (Some 17) None None,Some (body (Some 17) None None));
(719%N,body (Some (-209)) None (Some 7),None);
(720%N,body (Some (-410)) None (Some 20),None);
(721%N,body (Some (-9442)) None (Some 14),None);
(722%N,body (Some (-290)) None (Some 7),None);
(723%N,body (Some (-9060)) None (Some 14),Some (body (Some (-9063)) None (Some 11)));
(724%N,body (Some (-9457)) None (Some 14),None);
(725%N,body (Some 245) None (Some 7),None);
(726%N,body (Some (-2853)) None (Some 22),None);
(727%N,body (Some (-654)) None (Some 18),None);
(728%N,body (Some (-13230)) None (Some 23),None);
(729%N,body (Some (-1126)) None (Some 15),None);
(730%N,body (Some (-1127)) None (Some 15),None);
(731%N,body (Some 57) None None,None);
(732%N,body (Some (-90)) None None,None);
(733%N,body (Some (-400)) None (Some 30),None);
(734%N,body (Some (-1100)) None (Some 60),None);
(735%N,body (Some (-860)) None (Some 60),None);
(736%N,body (Some (-1165)) None (Some 35),None);
(737%N,body (Some (-1215)) None (Some (-55)),None);
(738%N,body (Some (-567)) None (Some 35),None);
(739%N,body (Some (-29154)) None (Some 68),None);
(740%N,body (Some (-19432)) None (Some 41),None);
(741%N,body (Some (-997)) None (Some 41),None);
(742%N,body (Some (-17829)) None (Some 47),None);
(743%N,body (Some (-46747)) None (Some 41),None);
(744%N,body (Some (-4810)) (Some (-1114)) (Some 18),None);
(745%N,body (Some (-9354)) None (Some 28),None);
(746%N,body (Some (-1126)) None (Some 15),None);
(747%N,body (Some (-1127)) None (Some 15),None);
(748%N,body (Some (-2813)) None (Some 15),None);
(749%N,body (Some (-3904)) None (Some 17),None);
(750%N,body (Some (-3184)) None (Some 17),None);
(751%N,body (Some (-4105)) None (Some 16),None);
(752%N,body (Some (-275455)) (Some (-1113)) (Some 17),None);
(753%N,body (Some (-6225)) (Some (-1115)) (Some 16),None);
(754%N,body (Some (-380504)) (Some (-1115)) (Some 16),None);
(755%N,body (Some (-1126)) None (Some 15),None);
(756%N,body (Some (-4349)) None (Some 15),None);
(757%N,body (Some (-6129)) (Some (-1117)) (Some 15),None);
(758%N,body (Some (-853515)) (Some (-1113)) (Some 17),None);
(759%N,body (Some (-853630)) (Some (-1228)) (Some (-98)),None);
(760%N,body (Some (-5637)) None (Some 16),None);
(761%N,body (Some (-1498497)) (Some (-1115)) (Some 16),None);
(762%N,body (Some (-151399)) None (Some 16),None);
(763%N,body (Some (-9222)) (Some (-1116)) (Some 16),None);
(764%N,body (Some (-15268)) (Some (-1314)) (Some 15),None);
(765%N,body (Some (-10895670)) (Some (-1114)) (Some 16),None);
(766%N,body (Some 100) None None,None);
(767%N,body (Some (-217)) None None,None);
(768%N,body (Some (-1126)) None (Some 15),None);
(769%N,body (Some (-793)) None (Some 24),None);
(770%N,body (Some (-106970)) None (Some 53),None);
(771%N,body (Some (-1738)) None (Some 32),None);
(772%N,body (Some (-4771)) (Some (-1114)) (Some 18),None);
(773%N,body (Some (-27761)) None (Some 30),None);
(774%N,body (Some (-27827)) None (Some 26),Some (body (Some (-27830)) None (Some 23)));
(775%N,body (Some (-966)) None (Some 16),None);
(776%N,body (Some (-55869)) (Some (-1115)) (Some 16),None);
(777%N,body (Some (-6427)) (Some (-1116)) (Some 15),Some (body (Some (-6430)) (Some (-1119)) (Some 12)));
(778%N,body (Some (-1629)) None (Some 15),None);
(779%N,body (Some (-205)) None None,None);
(780%N,body (Some (-1126)) None (Some 15),None);
(781%N,body (Some (-1596)) None (Some 7),None);
(782%N,body (Some (-307863)) (Some (-1115)) (Some 16),None);
(783%N,body (Some (-1849)) (Some (-2403)) (Some 18),None);
(784%N,body (Some (-4536)) (Some (-1114)) (Some 18),None);
(785%N,body (Some (-2685)) (Some (-1115)) (Some 16),None);
(786%N,body (Some (-72207)) (Some (-1116)) (Some 16),Some (body (Some (-72210)) (Some (-1119)) (Some 13)));
(787%N,body (Some (-966)) (Some (-6896)) (Some 16),None);
(788%N,body (Some (-57661)) (Some (-1115)) (Some 16),None);
(789%N,body (Some (-6180)) (Some (-1116)) (Some 15),None);
(790%N,body (Some (-277531)) (Some (-1115)) (Some 16),None);
(791%N,body (Some (-393897)) (Some (-1113)) (Some 18),None);
(792%N,body (Some (-893239)) (Some (-1104)) (Some 28),None);
(793%N,body (Some (-15202)) (Some (-1104)) (Some 28),None);
(794%N,body (Some (-528)) (Some (-2413)) (Some 18),None);
(795%N,body (Some (-55104)) None (Some 26),None);
(796%N,body (Some (-193837)) None (Some 67),None);
(797%N,body (Some (-285)) None (Some 7),None);
(798%N,body (Some (-56620)) (Some (-1115)) (Some 16),None);
(799%N,body (Some (-256859)) (Some (-1101)) (Some 21),None);
(800%N,body (Some (-126793)) (Some (-1114)) (Some 17),None);
(801%N,body (Some (-638943)) (Some (-1115)) (Some 16),None);
(802%N,body (Some (-4657)) (Some (-1113)) (Some 19),None);
(803%N,body (Some (-219515)) (Some (-1116)) (Some 16),None);
(804%N,body (Some (-864641)) (Some (-1115)) (Some 16),None);
(805%N,body (Some (-101)) (Some (-1337)) (Some 7),None);
(806%N,body (Some (-643)) (Some (-1762)) (Some 7),None);
(807%N,body (Some (-1507)) None (Some 17),None);
(808%N,body (Some (-10939806)) (Some (-1114)) (Some 18),None);
(809%N,body (Some 7794) (Some (-1341)) (Some 14),None);
(810%N,body (Some (-3174)) (Some (-1116)) (Some 16),None);
(811%N,body (Some (-3797)) (Some (-1115)) (Some 17),None);
(812%N,body (Some (-3174)) (Some (-1116)) (Some 16),None);
(813%N,body (Some (-3797)) (Some (-1115)) (Some 17),None);
(814%N,body (Some (-8355)) (Some (-1115)) (Some 17),None);
(815%N,body (Some (-2639)) (Some (-1116)) (Some 16),None);
(816%N,body (Some (-2864)) (Some (-1116)) (Some 16),None);
(817%N,body (Some (-7128)) (Some (-1116)) (Some 16),None);
(818%N,body (Some 7754) (Some 6442) (Some 7371),None);
(819%N,body (Some (-112)) None None,None);
(820%N,body (Some (-112)) None None,None);
(821%N,body (Some (-4885)) (Some (-210)) (Some 7),None);
(822%N,body (Some (-7139)) (Some (-210)) (Some 7),None);
(823%N,body (Some (-4885)) (Some (-210)) (Some 7),None);
(824%N,body (Some (-7139)) (Some (-210)) (Some 7),None);
(825%N,body (Some (-10835)) (Some (-210)) (Some 7),None);
(826%N,body (Some (-4349)) (Some (-210)) (Some 7),None);
(827%N,body (Some (-4574)) (Some (-210)) (Some 7),None);
(828%N,body (Some (-8838)) (Some (-210)) (Some 7),None);
(829%N,body (Some (-656)) None (Some 16),None);
(830%N,body (Some (-916)) (Some (-919)) (Some 22),None);
(831%N,body (Some (-5728)) (Some (-922)) (Some 22),None);
(832%N,body (Some (-8016)) (Some (-406)) (Some 22),None);
(833%N,body (Some (-7626)) (Some (-922)) (Some 22),None);
(834%N,body (Some (-7468)) (Some (-210)) (Some 7),None);
(835%N,body (Some (-3340)) None (Some 19),None);
(836%N,body (Some (-14578)) (Some (-3202)) (Some 27),None);
(837%N,body (Some (-1929)) (Some (-719)) (Some 7),None);
(838%N,body (Some (-6831)) (Some (-1113)) (Some 17),None);
(839%N,body (Some (-1467)) (Some (-2651)) (Some 19),None);
(840%N,body (Some (-1973)) None (Some 19),None);
(841%N,body (Some (-343)) None None,None);
(842%N,body (Some (-2514)) None (Some 7),None);
(843%N,body (Some (-9452)) (Some (-1460)) (Some 19),None);
(844%N,body (Some (-1271)) None (Some 45),None);
(845%N,body (Some (-4071)) (Some (-912)) (Some 17),None);
(846%N,body (Some (-971)) (Some (-912)) (Some 17),None);
(847%N,body (Some (-5541)) (Some (-1106)) (Some 17),None);
(848%N,body (Some (-21011)) (Some (-215)) (Some 7),None);
(849%N,body (Some (-967)) (Some (-2810)) (Some 15),None);
(850%N,body (Some (-14401)) (Some (-1102)) (Some 21),None);
(851%N,body (Some (-1146)) None (Some 17),None);
(852%N,body (Some (-20211)) (Some (-915)) (Some 15),None);
(853%N,body (Some (-20229)) (Some (-1310)) (Some 16),None);
(854%N,body (Some (-53007)) (Some (-909)) (Some 21),None);
(855%N,body (Some (-112)) None None,None);
(856%N,body (Some (-112)) None None,None);
(857%N,body (Some (-2349)) None (Some 21),None);
(858%N,body (Some (-444)) (Some (-818)) (Some 7),None);
(859%N,body (Some (-1762)) (Some (-915)) (Some 15),None);
(860%N,body (Some (-48532)) (Some (-1112)) (Some 17),None);
(861%N,body (Some (-78372)) (Some (-1114)) (Some 15),None);
(862%N,body (Some (-12368)) (Some (-508)) (Some 40),None);
(863%N,body (Some (-182472)) (Some (-1112)) (Some 16),None);
(864%N,body (Some (-740)) (Some (-1123)) (Some 15),None);
(865%N,body (Some (-28950)) (Some (-1114)) (Some 15),None);
(866%N,body (Some (-1733)) (Some (-908)) (Some 19),None);
(867%N,body (Some (-316420)) (Some (-903)) (Some 25),None);
(868%N,body (Some (-539141)) (Some (-908)) (Some 22),None);
(869%N,body (Some (-696900)) (Some (-407)) (Some 20),None);
(870%N,body (Some (-697102)) (Some (-604)) (Some 14),None);
(871%N,body (Some (-697304)) (Some (-801)) (Some 14),None);
(872%N,body (Some (-697506)) (Some (-998)) (Some 14),None);
(873%N,body (Some (-697708)) (Some (-1195)) (Some 14),None);
(874%N,body (Some (-697910)) (Some (-1392)) (Some 14),None);
(875%N,body (Some (-698112)) (Some (-1589)) (Some 14),None);
(876%N,body (Some (-698314)) (Some (-1786)) (Some 14),None);
(877%N,body (Some (-2218)) (Some (-1981)) (Some 16),None)
] None.

Theorem guest_wtable_checked : check_wtable guest_kinds (Z.of_N 118) guest_wdata QaYK.metered=true.
Proof. vm_compute; reflexivity. Qed.
 
Theorem guest_wentry_checked : wentry_ok 118 guest_wdata 0 58=true.
Proof. vm_compute; reflexivity. Qed.
End QdKH.

Module QdKI.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.

Import QaPC.

Import QbZ5.


Import QbE0 Qa6a Qbd8 QbH0 QbXc Qb4l QaZ9 QaYK Qcr2 QdKH.
Import ZArith.
Open Scope N_scope.


 
Lemma renamed_halts {c F} : halt_assum F c (fromAList metered).
Proof. eapply installed_halt_stub. rewrite lookup_fromAList. vm_compute. reflexivity. Qed.
Lemma word_flatten_finish {c F} (s:stackSem.state 64 c F) wr out :
code s=fromAList metered -> word_outcome wr out ->
let r:=OPTION_MAP gc.compile_result wr in
halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt (code s) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1).
Proof.
intros code_ok result. destruct wr as [[|ret v| | | | | |]|]; cbn [word_outcome] in result;try contradiction.
all: lazymatch type of result with _ /\ _ => destruct result as [-> ->]; right;exists 1;split; [reflexivity|]; split;[reflexivity|rewrite code_ok;exact renamed_halts]
| _ => subst out;left;reflexivity end.
Qed.

Local Opaque metered.
Definition weighted_entry_rate (c F:Type) (cost:work 64->N) (R B:N) : Prop :=
forall (s1:stackSem.state 64 c F) r s2 t1 out,
code s1=fromAList metered ->
(forall i,FST(SND(compile_oracle s1 i))=[]) -> evaluate(Call None (inl 0) None,s1)=(r,s2) ->
state_rel s1 t1 -> loc_to_pc 0 0 (labSem.code t1)=Some(pc t1) ->
(halt_view r=Some(targetSem.Halt out) \/
exists n,r=Some(Result(Loc n 0)) /\ out=Success /\
(forall u:stackSem.state 64 c F,subspt (code s1) (code u) /\ clock u<>0 ->
exists v,evaluate(Call None (inl n) None,u)=(Some(stackSem.Halt(Word(n2w 0))),v) /\
ffi v=ffi u /\ clock v=clock u-1)) ->
exists ticks t2,labSem.evaluate(labSem.set_clock ticks t1)=(targetSem.Halt out,t2) /\
labSem.ffi t2=ffi s2 /\ lab_weight cost (labSem.set_clock ticks t1)<=R*(clock s1-clock s2)+B.

Theorem guest_weighted_entry_table {c F} W R d B :
check_wtable W (Z.of_N R) d metered=true -> wentry_ok R d 0 B=true ->
weighted_entry_rate c F (kind_cost W) R B.
Proof.
intros checked side s1 r s2 t1 out code_ok empty run related start finish.
exact (weighted_entry_all W R d metered B 0 s1 r s2 t1 out checked side code_ok empty run related start finish).
Qed.

 
Theorem guest_weighted_entry_tight {c F} : weighted_entry_rate c F (kind_cost guest_kinds) 118 58.
Proof. exact (guest_weighted_entry_table guest_kinds 118 guest_wdata 58 guest_wtable_checked guest_wentry_checked). Qed.

Theorem stack_to_lab_at_weight {c F} cost R B (s:stackSem.state 64 c F) (t:labSem.state 64 c F) limit out :
weighted_entry_rate c F cost R B ->
code s=fromAList metered -> (forall i,FST(SND(compile_oracle s i))=[]) ->
state_rel s t -> loc_to_pc 0 0 (labSem.code t)=Some(pc t) ->
(exists fuel wr v,fuel<=limit /\ evaluate(Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ word_outcome wr out) ->
exists ticks u, labSem.evaluate(labSem.set_clock ticks t)=(targetSem.Halt out,u) /\
lab_weight cost (labSem.set_clock ticks t)<=R*limit+B.
Proof.
intros rate cod empty related start (fuel & wr & v & bound & exec & result).
destruct (rate (set_clock fuel s) _ v (labSem.set_clock fuel t) out cod empty exec
(state_rel_with_clock fuel s t related) start (word_flatten_finish (set_clock fuel s) wr out cod result))
as (ticks & u & run & trace & total).
exists ticks,u. split;[exact run|].
change (lab_weight cost (labSem.set_clock ticks t)<=R*(fuel-clock v)+B) in total.
eapply N.le_trans;[exact total|]. apply N.add_le_mono_r,N.mul_le_mono_l. clear -bound. lia.
Qed.
End QdKI.

Module QdKJ.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qboe QS9 Qa9N Qo0 Qak Qhx Qa0a Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbqY QbpQ.

Import QbDk Qa6a Qbd8 QbH0 QbRC QcCs Qb66 QdKI QcIz.
Definition renamed_run input ms out fuel : Prop := exists wr v,
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=
(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ word_outcome wr out.
Definition covered_starts (P:_ -> _ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,sourceBehaviour input=Terminate out events ->
coveredOutcome out -> forall ms,target_state_rel riscvTarget bootstrapEndpoint ms -> P input ms out.
Definition renamed_run_budget limit : Prop :=
covered_starts (fun input ms out=>exists fuel,fuel<=limit /\ renamed_run input ms out fuel).

 
Definition native_rate x y : Prop := forall input ms out fuel,
target_state_rel riscvTarget bootstrapEndpoint ms -> renamed_run input ms out fuel -> native_halts input ms (x*fuel+y).

Theorem certificate_at_native_rate x y limit : native_rate x y -> renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (23077+(x*limit+y))) (finite (23077+(x*limit+y))).
Proof.
intros rate runs. apply finite_of_native_halts;[|exact baseline_certificate].
intros input gas out events src covered ms R. destruct (runs input gas out events src covered ms R) as (fuel & bound & run).
apply (native_halts_mono input ms (x*fuel+y));[|exact (rate input ms out fuel R run)].
apply N.add_le_mono_r,N.mul_le_mono_l,bound.
Qed.



 
Theorem weighted_native_rate cost R B : guest_covered cost=true ->
weighted_entry_rate lab_to_target.config HostMemory cost R B -> native_rate R B.
Proof.
intros checked rate input ms out fuel Rel (wr & v & run & outcome).
destruct (stack_to_lab_at_weight cost R B (named_start input ms) (guest_lab_start input ms) fuel out rate eq_refl (fun _=>eq_refl)
(named_start_related input ms) (named_entry_location input ms)
(ex_intro _ fuel (ex_intro _ wr (ex_intro _ v (conj (N.le_refl _) (conj run outcome))))))
as (ticks & u & exec & total).
exact (native_halts_mono input ms _ _ total (weighted_run_halts cost input ms ticks out u checked Rel exec)).
Qed.

Theorem guest_native_rate : native_rate 118 58.
Proof. exact (weighted_native_rate (kind_cost guest_kinds) 118 58 guest_kinds_cover guest_weighted_entry_tight). Qed.

 
Definition weighted_score limit := 23077+(118*limit+58).
Theorem weighted_run_certificate limit : renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (weighted_score limit)) (finite (weighted_score limit)).
Proof. exact (certificate_at_native_rate 118 58 limit guest_native_rate). Qed.
End QdKJ.

Module QcIA.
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
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.



Import stack_removeProof.
Import BaselineCompiler.
Import CompilerConfig.

Import RegisterNameFacts.
Import QcgH QcgI QcgJ.


Import QaGG QaZ9 QcrQ QaUd QbTW.

Import QaYK.
Lemma reachable_metered : removable_table 6 allocated=true.
Proof. vm_compute;reflexivity. Qed.
Theorem renamed_guest_run {c F} (s:state 64 c F) oracle rename_oracle bm space fuel r u :
let removed := stack_namesProof.make_init guest_names (fromAList measured_removed) rename_oracle s in
let before := make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList allocated) removed in
discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle allocated removed ->
propagate_these removed bm space -> (forall i,FST(SND(oracle i))=[]) ->
code s=fromAList metered ->
compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
evaluate(Call None (inl bvl_to_bvi.InitGlobals_location) None,set_clock fuel before)=(r,u) -> r<>Some Error ->
exists v,evaluate(Call None (inl 0) None,set_clock (fuel+1) s)=(r,v) /\ ffi v=ffi u.
Proof.
intros removed before discharge propagate empty code_ok oracle_ok alloc store stack run ok.
destruct (remove_init_run 6 guest_gen guest_heap_limit bm space guest_frame_reg bvl_to_bvi.InitGlobals_location removed
(asm.addr_offset ac) allocated oracle fuel r u discharge propagate reachable_metered ltac:(discriminate) empty run ok)
as (v & exec & trace).
rewrite <-renamed_eq in code_ok.
destruct (names_entry guest_names measured_removed rename_oracle s 0 (fuel+1) r v riscv_names_bijective code_ok oracle_ok
alloc store stack exec) as (w & named & events).
exists w; split; [exact named|now rewrite events].
Qed.
End QcIA.

Module Qc54.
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
Local Ltac stk_fields :=
cbn [regs fp_regs store stack stack_space memory mdomain sh_mdomain bitmaps compile
compile_oracle code_buffer data_buffer gc_fun use_stack use_store use_alloc clock code
ffi ffi_save_regs be
set_regs set_fp_regs set_store_fld set_stack set_stack_space set_memory set_mdomain
set_sh_mdomain set_bitmaps set_compile set_compile_oracle set_code_buffer
set_data_buffer set_gc_fun set_use_stack set_use_store set_use_alloc set_clock set_code
set_ffi set_ffi_save_regs set_be
set_var set_fp_var set_store empty_env dec_clock unset_var I fst snd] in *.
Lemma inst_with_code i (s : state a c ffi_t) k :
inst i (set_code k s) = OPTION_MAP (fun s => set_code k s) (inst i s).
Proof.
assert (W : forall e, word_exp (set_code k s) e = word_exp s e) by (apply word_exp_cong; reflexivity).
assert (V : forall xs, get_vars xs (set_code k s) = get_vars xs s).
{ induction xs as [|x0 xs IH]; cbn; [reflexivity|]. rewrite IH; reflexivity. }
assert (M : forall x y, mem_store x y (set_code k s) = OPTION_MAP (fun s => set_code k s) (mem_store x y s)).
{ intros; unfold mem_store; stk_fields. destruct (classical_dec _); reflexivity. }
destruct i as [| | x | m r [ad w] | f]; [| | destruct x | destruct m | destruct f];
cbn [inst]; unfold assign; rewrite ?W, ?V; try reflexivity;
unfold get_var, mem_load, get_fp_var; stk_fields;
repeat (rewrite ?M; cbn [option_map];
match goal with
| |- context [match ?x with _ => _ end] => destruct x eqn:?; cbn beta iota zeta
end);
first [reflexivity | cbn [option_map] in *; congruence].
Qed.
Fixpoint independent (p:prog a) :=
match p with
| Seq l r | If _ _ _ l r => independent l && independent r
| Inst _ | Skip => true
| LocValue _ i j => (i =? 1)%N && (j =? 0)%N
| _ => false end.
Lemma init_transport : forall (prog0:prog a) (st:state a c ffi_t) t k,
evaluate (prog0,st)=(None,t) -> independent prog0=true ->
loc_check k (1%N,0%N) ->
evaluate (prog0,set_code k st)=(None,set_code k t).
Proof.
induction prog0; intros st t k H Hn L; cbn [independent] in Hn;try discriminate;
rewrite evaluate_eqn in H |- *;cbn [evaluate_body] in H |- *.
- injection H as <-;reflexivity.
- rewrite inst_with_code. destruct (inst i st); [injection H as <-;reflexivity|discriminate].
- apply andb_prop in Hn as [Hn1 Hn2]. rewrite !fix_clock_evaluate in *.
destruct (evaluate (prog0_1,st)) as [[r|] s1] eqn:E1;[discriminate|].
rewrite (IHprog0_1 st s1 k E1 Hn1 L). now apply IHprog0_2.
- apply andb_prop in Hn as [Hn1 Hn2].
replace (get_var_imm r (set_code k st)) with (get_var_imm r st) by (destruct r; reflexivity).
change (get_var n (set_code k st)) with (get_var n st).
destruct (get_var n st), (get_var_imm r st); try discriminate.
destruct (wordSem.word_cmp c0 w w0) as [[]|];try discriminate.
+ now apply IHprog0_1.
+ now apply IHprog0_2.
- apply andb_prop in Hn as [E F]. apply N.eqb_eq in E,F;subst.
destruct (classical_dec _) in H;[|discriminate].
destruct (classical_dec _);[injection H as <-;reflexivity|contradiction].
Qed.
End Init.
End Qc54.

Module QdKK.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QaZ9 Qb66 QaUd QaRq QcIA QaYK Qc54.

Local Opaque metered ds measured_removed allocated.

Lemma checked_allocated :
EVERY (fun '(n,p) => andb (stackProps.reg_bound p guest_frame_reg) (backend_common.stack_num_stubs <=? n+1)%N) allocated.
Proof. vm_compute;reflexivity. Qed.
End QdKK.

Module QdKL.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QaZ9 Qb66 QcIz QaUd QaRq QcIA QaYK Qc54 QdKK.

Local Opaque metered ds measured_removed allocated.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList measured_removed) stack_oracle (named_start input ms).
Lemma removed_code input ms :
removed_start input ms = stackSem.set_code (fromAList measured_removed) (QbgP.removed_start input ms).
Proof.
unfold removed_start,QbgP.removed_start,named_start,Qb61.named_start.
unfold Qb66.guest_lab_start,QbJs.guest_lab_start.
generalize QcIy.measured_sections QcIr.measured_sections.
generalize (fromAList metered) (fromAList QaZ9.metered)
(fromAList measured_removed) (fromAList QbgO.measured_removed).
abstract (intros;reflexivity).
Qed.
Lemma entry_present : 1 IN sptree.domain (fromAList measured_removed).
Proof.
rewrite <-QaYK.removed_eq. generalize allocated.
abstract (intros a; apply sptree.domain_lookup; eexists; rewrite sptree.lookup_fromAList;reflexivity).
Qed.
Lemma generic_discharge (s:stackSem.state 64 lab_to_target.config HostMemory) :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle QbgO.allocated s ->
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle allocated (stackSem.set_code (fromAList measured_removed) s).
Proof.
intros H. destruct H as
(_ & OR & CO & _ & SP & _ & SAVE & ST & STO & AL & LIMIT).
unfold stack_removeProof.discharge_these.
split;[exact checked_allocated|]. split;[exact OR|]. split;[exact CO|].
split;[rewrite QaYK.removed_eq;reflexivity|]. split;[exact SP|].
split.
- exact entry_present.
- exact (conj SAVE (conj ST (conj STO (conj AL LIMIT)))).
Qed.
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle allocated (removed_start input ms).
Proof.
rewrite removed_code. apply generic_discharge,QbgP.named_discharge.
Qed.
Import Qc5R.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. rewrite removed_code. generalize (QbgP.removed_memory_setup input ms R).
generalize (QbgP.removed_start input ms). abstract (intros s H;exact H).
Qed.

Definition allocated_start input ms :=
stack_removeProof.make_init_any guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms := guest_raw_input stack_oracle (allocated_start input ms).

Lemma reduce_code (t:stackSem.state 64 lab_to_target.config HostMemory) cd cd' k g off reg bm co :
stack_removeProof.init_reduce g false off reg cd bm 0 co (stackSem.set_code k t) =
stackSem.set_code cd (stack_removeProof.init_reduce g false off reg cd' bm 0 co t).
Proof.
unfold stack_removeProof.init_reduce.
assert (Eregs:stackSem.regs (stackSem.set_code k t)=stackSem.regs t) by reflexivity. rewrite Eregs.
assert (Efp_regs:stackSem.fp_regs (stackSem.set_code k t)=stackSem.fp_regs t) by reflexivity. rewrite Efp_regs.
assert (Ememory:stackSem.memory (stackSem.set_code k t)=stackSem.memory t) by reflexivity. rewrite Ememory.
assert (Esh_mdomain:stackSem.sh_mdomain (stackSem.set_code k t)=stackSem.sh_mdomain t) by reflexivity. rewrite Esh_mdomain.
assert (Ecompile:stackSem.compile (stackSem.set_code k t)=stackSem.compile t) by reflexivity. rewrite Ecompile.
assert (Ecode_buffer:stackSem.code_buffer (stackSem.set_code k t)=stackSem.code_buffer t) by reflexivity. rewrite Ecode_buffer.
assert (Egc_fun:stackSem.gc_fun (stackSem.set_code k t)=stackSem.gc_fun t) by reflexivity. rewrite Egc_fun.
assert (Eclock:stackSem.clock (stackSem.set_code k t)=stackSem.clock t) by reflexivity. rewrite Eclock.
assert (Effi:stackSem.ffi (stackSem.set_code k t)=stackSem.ffi t) by reflexivity. rewrite Effi.
assert (Effi_save_regs:stackSem.ffi_save_regs (stackSem.set_code k t)=stackSem.ffi_save_regs t) by reflexivity. rewrite Effi_save_regs.
assert (Ebe:stackSem.be (stackSem.set_code k t)=stackSem.be t) by reflexivity. rewrite Ebe.
cbv beta iota zeta delta [stackSem.set_code stackSem.regs stackSem.fp_regs stackSem.store stackSem.stack stackSem.stack_space stackSem.memory stackSem.mdomain stackSem.sh_mdomain stackSem.bitmaps stackSem.compile stackSem.compile_oracle stackSem.code_buffer stackSem.data_buffer stackSem.gc_fun stackSem.use_stack stackSem.use_store stackSem.use_alloc stackSem.clock stackSem.ffi stackSem.ffi_save_regs stackSem.be].
reflexivity.
Qed.
Lemma input_code (t:stackSem.state 64 lab_to_target.config HostMemory) k :
guest_raw_input stack_oracle (stackSem.set_code k t)=guest_raw_input stack_oracle t.
Proof. destruct t;reflexivity. Qed.
Lemma recover (t:stackSem.state 64 lab_to_target.config HostMemory) cd cd' k :
guest_raw_input stack_oracle (stack_removeProof.init_reduce guest_gen false (asm.addr_offset ac) guest_frame_reg cd bitmaps 0 stack_oracle (stackSem.set_code k t)) =
guest_raw_input stack_oracle (stack_removeProof.init_reduce guest_gen false (asm.addr_offset ac) guest_frame_reg cd' bitmaps 0 stack_oracle t).
Proof.
rewrite (reduce_code t cd cd' k). apply input_code.
Qed.
Lemma restored_start input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
compiled_stack_start input ms = QbgP.compiled_stack_start input ms.
Proof.
intros R.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (QbgP.named_discharge input ms) (QbgP.removed_memory_setup input ms R))) as (w & old & _).
unfold compiled_stack_start,QbgP.compiled_stack_start,allocated_start,QbgP.allocated_start,stack_removeProof.make_init_any.
rewrite opt,old.
destruct (stackSem.evaluate (stack_remove.init_code guest_gen guest_heap_limit guest_frame_reg,QbgP.removed_start input ms)) as [[r|] t] eqn:E.
{ unfold stack_removeProof.make_init_opt in old. rewrite E in old;discriminate. }
assert (L:stackSem.loc_check (fromAList measured_removed) (1,0)).
{ left. split;[reflexivity|exact entry_present]. }
pose proof (init_transport _ _ _ _ E ltac:(vm_compute;reflexivity) L) as T.
rewrite <-removed_code in T.
rewrite (QbeZ.reduced_when_initialized _ _ _ _ _ _ _ _ _ _ _ _ T opt),
(QbeZ.reduced_when_initialized _ _ _ _ _ _ _ _ _ _ _ _ E old).
exact (recover t (fromAList allocated) (fromAList QbgO.allocated) (fromAList measured_removed)).
Qed.
End QdKL.

Module Qc55.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.

 
Definition C:N:=64.
Definition rates3:Type:=(N*N*N)%type.
Definition charge (z:rates3) (r e:N) :=
N.max (snd z) (N.max (fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Section Segments.
Context {a:N}.
Variable extra:option N->rates3.
Fixpoint fee (p:wordLang.prog a)(ret raise cont br post:N):N:=
match p with
| wordLang.Seq l r=>fee l ret raise cont br (fee r ret raise cont br post)
| wordLang.If _ _ _ l r=>N.max (fee l ret raise cont br post)(fee r ret raise cont br post)
| wordLang.Loop _ b _=>fee b ret raise 0 post 0
| wordLang.Call None d _ _=>charge (extra d) ret raise
| wordLang.Call (Some (_,(_, (q,_)))) d _ h=>charge (extra d) (fee q ret raise cont br post) (match h with None=>raise|Some (_, (t,_))=>fee t ret raise cont br post end)
| wordLang.Tick=>post-1
| wordLang.Raise _ => raise+2
| wordLang.ShareInst _ _ _=>post+ 2
| wordLang.Break _=>br|wordLang.Continue _=>cont|wordLang.Return _ _=>ret
| _=>post end.

Fixpoint checked (p:wordLang.prog a)(r e c b k:N):bool:=
match p with
|wordLang.Seq x y=>checked x r e c b (fee y r e c b k)&& checked y r e c b k
|wordLang.If _ _ _ x y=>checked x r e c b k && checked y r e c b k
|wordLang.Loop _ x _=>let v:=fee x r e 0 k 0 in let l:=v-1 in
(fee x r e l k l<=?v)&& checked x r e l k l
|wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>checked q r e c b k && match h with None=>true|Some (_, (t,_))=>checked t r e c b k end
|_=>true end.
Fixpoint supported (p:wordLang.prog a) : bool :=
match p with
| wordLang.Break n|wordLang.Continue n=>n=?0
| wordLang.Call _ None _ _=>false
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>supported q && match h with None=>true|Some (_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match primitive_price p with Some _=>true|None=>false end end.
End Segments.


Definition pair {a} x (p:wordLang.prog a):=(fee x p C 0 0 0 0,fee x p 0 C 0 0 0,fee x p 0 0 0 0 0).
Definition improve (a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a (snd(snd t))))WordPipeline.optimized) in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0) end|None=>(8192,8192,8192) end.
Fixpoint rates (n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) | Datatypes.S k=>improve (rates k) end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a (snd(snd t))))WordPipeline.optimized).
Definition premium (d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0) end|None=>(8192,8192,8192) end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t) in supported p && (bool_decide(pair premium p = premium(Some(fst t)))) &&
checked premium p C 0 0 0 0 && checked premium p 0 C 0 0 0 && checked premium p 0 0 0 0 0.
Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque final_table.
End Qc55.

Module Qbue.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qc55.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Definition short (z:option(wordSem.result a)):=match z with
|Some(wordSem.Break n)|Some(wordSem.Continue n)=>n=0|_=>True end.
Definition due (nr ex co br post:N) (r:option(wordSem.result a)):=match r with
| None=>post | Some(wordSem.Exception _ _)=>ex
| Some(wordSem.Result _ _)=>nr | Some(wordSem.Break _)=>br |Some(wordSem.Continue _)=>co
| _=>0 end.
Definition paid ac p s nr ex co br post:Prop:=
exists k,bounded_goal k ac (p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) -> short r /\
2*k+due nr ex co br post r+wordSem.clock u<=fee premium p nr ex co br post+wordSem.clock s.
Variables nr ex co br:N.
Lemma seq_paid ac p q s post:
paid ac p s nr ex co br (fee premium q nr ex co br post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u nr ex co br post) ->
paid ac (wordLang.Seq p q) s nr ex co br post.
Proof.
intros (k & B & L) H.
destruct(wordSem.evaluate(p,s))as[[z|] u]eqn:E.
- exists (sequence_grade p s k (fun _=>0));split.
+ apply sequence_simulation;[exact B|intros ? X;congruence].
+ specialize(L _ _ eq_refl);unfold sequence_grade;rewrite E;cbn [fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as <- <-.
cbn [fee];destruct z;cbn [due]in *;intuition lia.
- destruct(H _ eq_refl)as(j & D & J).
exists (sequence_grade p s k (fun _=>j));split.
+ apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as <-;exact D].
+ specialize(L _ _ eq_refl);unfold sequence_grade;rewrite E;cbn [fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn [fee due] in *;intuition lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s nr ex co br post -> paid ac q s nr ex co br post -> paid ac (wordLang.If cmp reg ri p q) s nr ex co br post.
Proof.
intros (k & B & L)(j & D & J).
exists(branch_grade cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold branch_grade;rewrite wordSem.evaluate_eqn in R;cbn [wordSem.evaluate_body]in R;cbn [fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as <- _;cbn[due short];split;[exact Logic.I|lia]].
- specialize(L _ _ R);intuition lia.
- specialize(J _ _ R);intuition lia.
Qed.
End Credit.
End Qbue.

Module Qbxq.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition shift d s:=wordSem.set_clock (wordSem.clock s+d)(wordSem.set_code book s).
Definition good (r:option(wordSem.result 64)):=r<>Some wordSem.Error /\r<>Some wordSem.TimeOut.
Definition track ac p s r u d b:=forall pad,
wordSem.evaluate(p,shift (d+pad) s)=(r,shift pad u) /\ bounded_goal b ac(p,shift(d+pad)s).
Definition paid ac l p s nr ex co br post:Prop:=
forall r u,wordSem.evaluate(p,s)=(r,u) -> good r -> short r /\
exists d b,track ac (mark l p) s r u d b /\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=fee (2*N.of_nat l) premium p nr ex co br post+wordSem.clock s.
Lemma sequence ac p q s u v r d b e j:
track ac p s None u d b ->track ac q u r v e j ->
track ac (wordLang.Seq p q) s r v (d+e) (b+j).
Proof.
intros P Q pad;rewrite <-N.add_assoc;destruct(P(e+pad))as[A B];destruct(Q pad)as[D E].
split;[rewrite wev_seq,A;exact D|].
pose proof(sequence_simulation ac p q (shift (d+(e+pad))s) b (fun _=>j) B) as S.
unfold sequence_grade in S;rewrite A in S;apply S;intros x H;injection H as <-;exact E.
Qed.
Lemma prefix ac p s u r d b n: track ac p s r u d b ->
track ac (wticks n p) s r u (N.of_nat n+d) b.
Proof.
intros T;induction n;[exact T|]. rewrite Nat2N.inj_succ.
replace (N.succ(N.of_nat n)+d)with(1+(N.of_nat n+d))by lia.
change b with(0+b). cbn[wticks];eapply sequence;[|exact IHn].
intro pad;split;[|apply tick_free]. rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body].
assert(Z:wordSem.clock(shift(1+pad)s)<>0)by(change(wordSem.clock s+(1+pad)<>0);lia).
rewrite(proj2(N.eqb_neq _ _) Z). unfold shift,wordSem.dec_clock;ws_fields.
replace(wordSem.clock s+(1+pad)-1)with(wordSem.clock s+pad)by lia;reflexivity.
Qed.
Variables nr ex co br post:N.
Lemma seq_paid ac l p q s:
paid ac l p s nr ex co br (fee (2*N.of_nat l) premium q nr ex co br post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac l q u nr ex co br post) ->
paid ac l (wordLang.Seq p q) s nr ex co br post.
Proof.
intros P Q r v R G;rewrite wev_seq in R.
destruct(wordSem.evaluate(p,s))as[[z|]u]eqn:E.
- injection R as <- <-;destruct(P _ _ E G)as[H[d[b[T L]]]];split;[assumption|].
exists d,b;split;[|destruct z;exact L].
intro pad;destruct(T pad)as[A B];cbn[mark];split;[rewrite wev_seq,A;reflexivity|].
pose proof(sequence_simulation ac (mark l p)(mark l q)(shift (d+pad)s)b(fun _=>0)B)as S.
unfold sequence_grade in S;rewrite A in S;apply S;intros;congruence.
- destruct(P _ _ E ltac:(split;discriminate))as[_[d[b[T L]]]].
destruct(Q _ eq_refl _ _ R G)as[H[e[j[U V]]]];split;[assumption|].
exists(d+e),(b+j);split;[exact(sequence _ _ _ _ _ _ _ _ _ _ _ T U)|cbn[fee due]in *;lia].
Qed.
End Credit.
End Qbxq.

Module QbTR.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Lemma cut_shift nm s x d:wordSem.cut_state nm s=Some x ->
wordSem.cut_state nm (shift d s)=Some(shift d x).
Proof.
unfold wordSem.cut_state. change (wordSem.locals(shift d s)) with(wordSem.locals s).
destruct(wordSem.cut_env _ _);[intros[= <-];reflexivity|discriminate].
Qed.
Lemma shift_dec s d:wordSem.clock s<>0 ->
wordSem.dec_clock(shift d s)=shift d (wordSem.dec_clock s).
Proof.
intro H;unfold shift,wordSem.dec_clock;ws_fields.
replace(wordSem.clock s+d-1)with(wordSem.clock s-1+d)by lia;reflexivity.
Qed.
Lemma round_bound ac names p en s x r u b j:
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
bounded_goal b ac (p,x) ->
(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
bounded_goal j ac(wordLang.Loop names p en,wordSem.dec_clock u)) ->
bounded_goal (b+if wordSem.cont_loop r then if wordSem.clock u=?0 then 0 else j else 0)
ac(wordLang.Loop names p en,s).
Proof.
intros X U B J;pose proof(loop_step ac names p en s (fun _=>b)(fun _=>j))as H.
unfold loop_step_grade in H;rewrite X in H;cbn beta iota in H;rewrite U in H.
apply H.
- intros y Y;injection Y as <-;exact B.
- intros y q v Y V;injection Y as <-;rewrite U in V;injection V as <- <-;exact J.
Qed.
Lemma another ac names p en s x r u z v d b e j:
wordSem.cut_state(names,LN)s=Some x ->track ac p x r u d b ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
track ac (wordLang.Loop names p en)(wordSem.dec_clock u)z v e j ->
track ac (wordLang.Loop names p en)s z v (d+e)(b+j).
Proof.
intros X T R N J pad;rewrite <-N.add_assoc.
destruct(T(e+pad))as[A B];destruct(J pad)as[E F1].
pose proof(cut_shift _ _ _ (d+(e+pad)) X)as Y.
assert(Z:(wordSem.clock(shift(e+pad)u)=?0)=false)by(apply N.eqb_neq;change(wordSem.clock u+(e+pad)<>0);lia).
split.
- rewrite wev_loop,Y,A,R,Z,shift_dec by exact N;exact E.
- pose proof(round_bound ac names p en _ _ _ _ b j Y A B)as K;rewrite R,Z in K.
apply K;intros;rewrite shift_dec by exact N;exact F1.
Qed.
Lemma last ac names p en s x r u z v d b:
wordSem.cut_state(names,LN)s=Some x ->track ac p x r u d b ->wordSem.cont_loop r=false ->
(if bool_decide(r=Some(wordSem.Break 0)) then wordSem.cut_state(en,LN)u=Some v /\z=None
else v=u /\ z=wordSem.exit_loop r) ->
track ac (wordLang.Loop names p en)s z v d b.
Proof.
intros X T R End0 pad;destruct(T pad)as[A B].
pose proof(cut_shift _ _ _ (d+pad) X)as Y.
split.
- rewrite wev_loop,Y,A,R. destruct(bool_decide _)eqn:D;destruct End0 as[L ->].
+ rewrite(cut_shift _ _ _ pad L);reflexivity.
+ now rewrite L.
- pose proof(round_bound ac names p en _ _ _ _ b 0 Y A B)as K;rewrite R,N.add_0_r in K;apply K;discriminate.
Qed.
End Credit.
End QbTR.

Module Qcr3.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import QbTR.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition ret_tag l (ret:option(list N*(wordLang.cutsets*(wordLang.prog 64*(N*N))))) :=
match ret with None=>None|Some(v,(a,(q,b)))=>Some(v,(a,(mark l q,b)))end.
Definition hand_tag l (h:option(N*(wordLang.prog 64*(N*N)))) :=
match h with None=>None|Some(v,(q,b))=>Some(v,(mark l q,b))end.
Lemma call_tag l ret dest args h:
supported (wordLang.Call ret dest args h:wordLang.prog 64)=true ->
mark l (wordLang.Call ret dest args h)=wordLang.Call(ret_tag l ret)dest args(hand_tag l h).
Proof. destruct ret as[[v[a[q b]]]|];[reflexivity|destruct h,dest;first[reflexivity|discriminate]]. Qed.
Lemma call_start ret dest args h s z v:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->good z ->
wordSem.clock s<>0 /\ exists p x r u,call_child ret dest args h s=Some(p,x) /\
wordSem.evaluate(p,x)=(r,u) /\ good r.
Proof.
intros E [G T];wev E;unfold call_child.
destruct(wordSem.get_vars args s);[|injection E as <- _;contradiction].
destruct(wordSem.bad_dest_args dest args);[injection E as <- _;contradiction|].
destruct(wordSem.find_code _ _ _ _)as[[ys[p sz]]|];[|injection E as <- _;contradiction].
destruct ret as[[vs[live[q[a b]]]]|].
- destruct (_ || _)%bool;[injection E as <- _;contradiction|].
destruct(wordSem.cut_envs _ _);[|injection E as <- _;contradiction].
destruct(wordSem.clock s=?0)eqn:Z;[injection E as <- _;contradiction|].
split;[now apply N.eqb_neq|]. rewrite wordSem.fix_clock_evaluate in E.
match type of E with context[wordSem.evaluate (?a,?x)]=>destruct(wordSem.evaluate (a,x))as[r u]eqn:R;exists a,x,r,u end.
split;[reflexivity|];split;[exact R|];split;intro X;subst r;injection E as <- _;contradiction.
- destruct(bool_decide _);[|injection E as <- _;contradiction].
destruct(wordSem.clock s=?0)eqn:Z;[injection E as <- _;contradiction|].
split;[now apply N.eqb_neq|]. match type of E with context[wordSem.evaluate (?a,?x)]=>destruct(wordSem.evaluate (a,x))as[r u]eqn:R;exists a,x,r,u end.
split;[reflexivity|];split;[exact R|];split;intro X;subst r;injection E as <- _;contradiction.
Qed.
Lemma pop_shift s d:wordSem.pop_env(shift d s)=option_map (shift d)(wordSem.pop_env s).
Proof.
unfold wordSem.pop_env;change(wordSem.stack(shift d s))with(wordSem.stack s).
destruct(wordSem.stack s)as[|[m a b [[n k]|]] xs];reflexivity.
Qed.
Lemma env_shift l h es ys sz s d:wordSem.clock s<>0 ->
wordSem.call_env ys sz (wordSem.push_env es (hand_tag l h)(wordSem.dec_clock(shift d s)))=
shift d (wordSem.call_env ys sz (wordSem.push_env es h(wordSem.dec_clock s))).
Proof.
intro Z;rewrite shift_dec by exact Z.
destruct h as[[v[q[a b]]]|];cbn[hand_tag];unfold wordSem.push_env;
change(wordSem.permute(shift d (wordSem.dec_clock s)))with(wordSem.permute(wordSem.dec_clock s));
destruct(wordSem.env_to_list _ _);reflexivity.
Qed.
End Credit.
End Qcr3.

Module QcIB.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import Qcr3 QbTR.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Lemma find_shift i xs ss ys p sz:
wordSem.find_code (Some i) xs (fromAList measured_words) ss=Some(ys,(p,sz)) ->
wordSem.find_code (Some i) xs book ss=Some(ys,(tag i p,sz)).
Proof.
unfold wordSem.find_code;destruct(lookup i (fromAList measured_words))as[[k q]|]eqn:E;[|discriminate].
rewrite(book_lookup _ _ _ E);destruct(LENGTH xs=?k);[intros[= <- <- <-];reflexivity|discriminate].
Qed.
Lemma vars_shift args d s:wordSem.get_vars args(shift d s)=wordSem.get_vars args s.
Proof. induction args;[reflexivity|cbn[wordSem.get_vars];rewrite IHargs;reflexivity]. Qed.
Lemma child_shift l ret i args h s p x d:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
call_child ret (Some i) args h s=Some(p,x) ->
call_child (ret_tag l ret)(Some i) args (hand_tag l h)(shift d s)=Some(tag i p,shift d x).
Proof.
intros M Z E;unfold call_child in *.
rewrite vars_shift.
destruct(wordSem.get_vars args s)as[xs|];[|discriminate].
change(wordSem.code(shift d s))with book.
change(wordSem.state_stack_size(shift d s))with(wordSem.state_stack_size s).
rewrite M in E.
destruct(wordSem.find_code _ _ _ _)as[[ys[q sz]]|]eqn:K;[|discriminate].
pose proof(find_shift _ _ _ _ _ _ K)as U.
destruct ret as[[vs[live[a[b g]]]]|];cbn[ret_tag wordSem.add_ret_loc]in U|-*;rewrite U.
- change(wordSem.locals(shift d s))with(wordSem.locals s);destruct(wordSem.cut_envs _ _);[|discriminate].
injection E as <- <-;rewrite env_shift by exact Z;reflexivity.
- injection E as <- <-;rewrite shift_dec by exact Z;reflexivity.
Qed.
Lemma follow_shift l ret h r u d:
call_follow(ret_tag l ret)(hand_tag l h)r(shift d u)=
option_map(fun '(q,y)=>(mark l q,shift d y))(call_follow ret h r u).
Proof.
destruct ret as[[vs[live[q lab]]]|],h as[[v[b labs]]|],r as[[| | | | | | |]|];
cbn[ret_tag hand_tag call_follow];try reflexivity;
rewrite pop_shift;destruct(wordSem.pop_env u);reflexivity.
Qed.
End Credit.
End QcIB.

Module QdKM.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import Qcr3 QbTR QcIB.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Lemma step_call l ret i args h s p x r u z v d e pad:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
call_child ret (Some i) args h s=Some(p,x) ->
wordSem.evaluate(p,x)=(r,u) ->
wordSem.evaluate(tag i p,shift d x)=(r,shift e u) ->
wordSem.evaluate(wordLang.Call ret (Some i) args h,s)=(z,v) ->good z ->
(call_follow ret h r u=None -> e=pad) ->
(forall q y,call_follow ret h r u=Some(q,y) ->
wordSem.evaluate(mark l q,shift e y)=(z,shift pad v)) ->
wordSem.evaluate(wordLang.Call(ret_tag l ret)(Some i) args(hand_tag l h),shift d s)=(z,shift pad v).
Proof.
intros M Z X E E1 P [G _] Eq K;unfold call_child in X;wev P;rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body].
rewrite vars_shift. destruct(wordSem.get_vars args s)as[xs|];[|discriminate].
destruct(wordSem.bad_dest_args _ _);[injection P as <- _;contradiction|].
rewrite M in P,X.
destruct(wordSem.find_code _ _ _ _)as[[ys[q sz]]|]eqn:Y;[|discriminate].
pose proof(find_shift _ _ _ _ _ _ Y)as U.
change(wordSem.code(shift d s))with book.
change(wordSem.state_stack_size(shift d s))with(wordSem.state_stack_size s).
assert(Z1:(wordSem.clock(shift d s)=?0)=false)by(apply N.eqb_neq;change(wordSem.clock s+d<>0);lia).
destruct ret as[[vs[live[a[b g]]]]|];cbn[ret_tag wordSem.add_ret_loc]in U|-*;rewrite U.
- destruct (_ || _)%bool;[injection P as <- _;contradiction|].
change(wordSem.locals(shift d s))with(wordSem.locals s).
destruct(wordSem.cut_envs _ _)as[envs|];[|discriminate].
injection X as <- <-.
rewrite (proj2(N.eqb_neq _ _)Z),wordSem.fix_clock_evaluate,E in P.
rewrite Z1,wordSem.fix_clock_evaluate,env_shift by exact Z;rewrite E1.
destruct r as[[loc vals|loc val| | | | | |]|];try solve[rewrite (Eq eq_refl);injection P as <- <-;first[contradiction|reflexivity]].
+ destruct (_ || _)%bool;[injection P as <- _;contradiction|].
rewrite pop_shift;cbn[call_follow]in K;destruct(wordSem.pop_env u)as[y|];[|injection P as <- _;contradiction].
cbn[option_map];change(wordSem.locals(shift e y))with(wordSem.locals y).
destruct(bool_decide _);[exact(K _ _ eq_refl)|injection P as <- _;contradiction].
+ destruct h as[[hv[handler[lab1 lab2]]]|];[|rewrite (Eq eq_refl);injection P as <- <-;reflexivity].
cbn[hand_tag];destruct(negb _);[injection P as <- _;contradiction|].
change(wordSem.locals(shift e u))with(wordSem.locals u).
destruct(bool_decide _);[exact(K _ _ eq_refl)|injection P as <- _;contradiction].
- destruct(bool_decide(h=None))eqn:H;[|injection P as <- _;contradiction].
apply bool_decide_spec in H;subst h;cbn[hand_tag];rewrite bool_decide_eq_true_2 by reflexivity.
injection X as <- <-.
rewrite (proj2(N.eqb_neq _ _)Z),E in P.
rewrite Z1,shift_dec by exact Z.
change (wordSem.call_env ys sz (shift d (wordSem.dec_clock s))) with (shift d (wordSem.call_env ys sz (wordSem.dec_clock s))).
rewrite E1,(Eq eq_refl).
destruct(wordSem.bad_fun_return r);injection P as <- <-;first[contradiction|reflexivity].
Qed.
End Credit.
End QdKM.

Module QdKN.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import Qcr3 QbTR QcIB QdKM.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Lemma tracked_call ac l ret i args h s p x r u z v d b e j:
wordSem.code s=fromAList measured_words ->wordSem.clock s<>0 ->
supported(wordLang.Call ret (Some i) args h)=true ->
call_child ret (Some i) args h s=Some(p,x) ->
wordSem.evaluate(p,x)=(r,u) ->track ac (tag i p) x r u d b ->
wordSem.evaluate(wordLang.Call ret (Some i) args h,s)=(z,v) ->good z ->
(call_follow ret h r u=None -> e=0) ->
(forall q y,call_follow ret h r u=Some(q,y) ->track ac (mark l q)y z v e j) ->
track ac (mark l (wordLang.Call ret (Some i) args h))s z v (d+e)(b+j).
Proof.
intros M Z S X E T P G Eq K pad;rewrite call_tag by exact S;rewrite <-N.add_assoc.
destruct(T(e+pad))as[A B].
split.
- eapply step_call;[exact M|exact Z|exact X|exact E|exact A|exact P|exact G| |].
+ intro H;now rewrite(Eq H).
+ intros q y H;exact(proj1(K q y H pad)).
- pose proof(child_shift l _ _ _ _ _ _ _ (d+(e+pad)) M Z X)as U.
apply call_components.
+ intros q y F1 _;rewrite U in F1;injection F1 as <- <-;exact B.
+ intros q y r1 u1 w t F1 _ F2 F3;rewrite U in F1;injection F1 as <- <-.
rewrite A in F2;injection F2 as <- <-;rewrite follow_shift in F3.
destruct(call_follow ret h r u)as[[w1 t1]|]eqn:Y;[|discriminate].
injection F3 as <- <-;exact(proj2(K _ _ eq_refl pad)).
Qed.
End Credit.
End QdKN.

Module QdKO.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qc55.
Import Qbue.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Variables nr ex co br post:N.
Lemma call_path_credit ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match call_follow ret h r u with
| None=>v=u /\ short z /\ due nr ex co br post z<=
match r with
| Some(wordSem.Result _ _)=>match ret with None=>nr|Some _=>0 end
| Some(wordSem.Exception _ _)=>match ret,h with Some _,Some _=>0|_,_=>ex end
| _=>0 end
| Some(q,y)=>wordSem.evaluate(q,y)=(z,v)
end.
Proof.
intros C0 nz body parent ok. unfold call_child in C0. wev parent.
destruct (wordSem.get_vars args s) as [xs|]; [|discriminate C0].
destruct (wordSem.bad_dest_args dest args); [injection parent as <- _; contradiction|].
destruct (wordSem.find_code _ _ _ _) as [[ys [q ss]]|]; [|discriminate C0].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.cut_envs live (wordSem.locals s)) as [envs|]; [|discriminate C0].
injection C0 as <- <-. rewrite (proj2 (N.eqb_neq _ _) nz),wordSem.fix_clock_evaluate,body in parent.
destruct r as [[loc vals|loc val| | | | | |]|]; cbn [call_follow]; try (injection parent as <- <-; first [contradiction|repeat split;try reflexivity;exact Logic.I]).
+ destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.pop_env u) as [y|]; [|injection parent as <- _; contradiction].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
+ destruct h as [[hv [handler [lab1 lab2]]]|]; [|injection parent as <- <-; repeat split;try reflexivity;exact Logic.I].
destruct (negb _); [injection parent as <- _; contradiction|].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
- injection C0 as <- <-. destruct (bool_decide _); [|injection parent as <- _; contradiction].
rewrite (proj2 (N.eqb_neq _ _) nz),body in parent.
destruct r as [[| | | | | | |]|];injection parent as <- <-;try contradiction;repeat split;try reflexivity;exact Logic.I.
Qed.

Lemma miss ret dest args h s z v:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->short z /\ due nr ex co br post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct (wordSem.get_vars args s);[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct (wordSem.bad_dest_args dest args);[injection R as <- _;split;[exact Logic.I|reflexivity]|].
destruct (wordSem.find_code _ _ _)as[[ys [q ss]]|];[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool;[injection R as <- _;split;[exact Logic.I|reflexivity]|].
destruct(wordSem.cut_envs live (wordSem.locals s));[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;split;[exact Logic.I|reflexivity]|discriminate].
- destruct(bool_decide _);[|injection R as <- _;split;[exact Logic.I|reflexivity]].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;split;[exact Logic.I|reflexivity]|discriminate].
Qed.
End Credit.
End QdKO.

Module Qc56.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import Qcr3 QbTR QcIB QdKN QdKO.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Definition child_due (d:option N) (r:option(wordSem.result 64)) (b c:N) :=
match r with
|Some(wordSem.Result _ _)=>b+C<=fst(fst(premium d))+c
|Some(wordSem.Exception _ _)=>b+C<=snd(fst(premium d))+c
|_=>b<=snd(premium d)+c end.
Lemma charged_child ac p x i r u:
pair premium i p=premium(Some i) ->
paid ac (rounds i) p x C 0 0 0 0 ->paid ac (rounds i) p x 0 C 0 0 0 ->paid ac (rounds i) p x 0 0 0 0 0 ->
wordSem.evaluate(p,x)=(r,u) ->good r ->
exists d k,track ac (tag i p) x r u d k /\ child_due (Some i) r (2*(d+k)+wordSem.clock u) (wordSem.clock x).
Proof.
intros P A B D E G.
destruct(A _ _ E G)as[_[a1[k1[T1 L1]]]];destruct(B _ _ E G)as[_[a2[k2[T2 L2]]]];destruct(D _ _ E G)as[_[a3[k3[T3 L3]]]].
unfold child_due;rewrite <-P;unfold pair;rewrite rounds_price.
destruct r as[[| | | | | | |]|];cbn[due fst snd]in *.
1:exists(N.of_nat(N.to_nat(levy i))+a1),k1;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
1:exists(N.of_nat(N.to_nat(levy i))+a2),k2;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
all:exists(N.of_nat(N.to_nat(levy i))+a3),k3;split;[apply prefix;assumption|rewrite N2Nat.id;lia].
Qed.
Variable l:nat.
Variables nr ex co br post:N.
Lemma cont_fee ret dest args h r u q y b ck :
call_follow ret h r u=Some(q,y) ->child_due dest r b ck ->
b+fee (2*N.of_nat l) premium q nr ex co br post<=fee (2*N.of_nat l) premium(wordLang.Call ret dest args h) nr ex co br post+1+ck.
Proof.
unfold call_follow. destruct ret as [[vs [live [k labels]]]|],r as [[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros [= <- _];cbn[fee child_due];unfold charge;lia.
- destruct h as[[v [p lab]]|];[|discriminate];intros [= <- _];cbn[fee child_due];unfold charge;lia.
Qed.
Lemma paid_call ac ret i args h s:
wordSem.code s=fromAList measured_words ->supported(wordLang.Call ret (Some i) args h)=true ->
(forall p x r u,call_child ret (Some i) args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->good r ->
exists d k,track ac (tag i p) x r u d k /\ child_due (Some i) r (2*(d+k)+wordSem.clock u) (wordSem.clock x)) ->
(forall p x r u q y,call_child ret (Some i) args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->call_follow ret h r u=Some(q,y) ->paid ac l q y nr ex co br post) ->
paid ac l (wordLang.Call ret (Some i) args h) s nr ex co br post.
Proof.
intros M S Body Next z v D G.
destruct(call_start _ _ _ _ _ _ _ D G)as[NZ[p[x[r[u[X [U H]]]]]]].
destruct(Body _ _ _ _ X NZ U H)as[d[k[K L]]].
pose proof(proj1(proj2(child_fields _ _ _ _ _ _ _ X)))as T.
pose proof(call_path_credit nr ex co br post _ _ _ _ _ _ _ _ _ _ _ X NZ U D (proj1 G))as Path.
destruct(call_follow ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ X NZ U Y _ _ Path G)as[Sh[e[j[J B]]]].
split;[exact Sh|];exists(d+e),(k+j);split.
+ eapply tracked_call;[exact M|exact NZ|exact S|exact X|exact U|exact K|exact D|exact G|congruence|].
intros q1 y1 E;rewrite Y in E;injection E as <- <-;exact J.
+ pose proof(proj2(follow_fields _ _ _ _ _ _ Y)).
pose proof(cont_fee ret (Some i) args h r u q y _ _ Y L);lia.
- destruct Path as[-> [Sh Le]];split;[exact Sh|];exists(d+0),(k+0);split.
+ eapply tracked_call;[exact M|exact NZ|exact S|exact X|exact U|exact K|exact D|exact G|auto|congruence].
+ destruct ret as[[vs [live [pr labels]]]|];destruct r as[[| | | | | | |]|];cbn[fee child_due]in *;unfold charge;try lia;destruct h as[[v0 [p0 lab]]|];lia.
Qed.
End Credit.
End Qc56.

Module QdKP.
 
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

Import QaYL QbeS QaRq.
Section Marks.
Context {c F:Type}.
Implicit Types (s t:state 64 (N*c) F) (p:prog 64).
Lemma marks_domain:domain(fromAList measured_words)=domain book.
Proof.
apply set_ext;intro i;rewrite !domain_lookup;unfold book,stamped;rewrite !lookup_fromAList.
generalize measured_words;induction l as[|[j [n q]] l IH];[reflexivity|].
cbn[List.map ALOOKUP];destruct(decide(j=i));[split;intros;eexists;reflexivity|auto].
Qed.
Ltac cs_const :=
unfold set_var, set_vars, unset_var, set_store, flush_state, dec_clock, set_fp_var in *;
cbn [code compile_oracle set_locals set_store_field set_memory set_fp_regs set_ffi set_code_buffer
set_data_buffer set_clock set_termdep set_stack set_locals_size set_permute set_handler set_stack_max];
first [ reflexivity
| match goal with
| E : inst _ _ = SOME _ |- _ => pose proof (inst_const_full _ _ _ E)
| E : mem_store _ _ _ = SOME _ |- _ => pose proof (mem_store_const _ _ _ _ E)
| E : jump_exc _ = SOME _ |- _ => pose proof (jump_exc_const _ _ _ E)
| E : alloc _ _ _ = _ |- _ => pose proof (alloc_code_gc_fun_const _ _ _ _ _ E)
| E : share_inst _ _ _ _ = _ |- _ => pose proof (share_inst_const _ _ _ _ _ _ E)
end; tauto ].

Lemma primitive_book p s r t b:primitive_price p=Some b ->code s=fromAList measured_words ->
evaluate(p,s)=(r,t) ->evaluate(p,set_code book s)=(r,set_code book t).
Proof.
intros P Code E;rewrite <-Qb63.tgo_self.
destruct p;try discriminate P;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
autorewrite with tgo_db;
repeat match goal with
| H:context[match ?x with _=>_ end] |- _=>
lazymatch x with context [match _ with _=>_ end]=>fail | _=>let X:=fresh in destruct x eqn:X;cbn[PAIR_MAP OPTION_MAP I]in *;autorewrite with tgo_db end
end;try solve[injection E as <- <-;rewrite ?Qb63.tgo_self;reflexivity].
4,5:rewrite <-marks_domain,<-Code;repeat match goal with H:classical_dec _=_ |- _=>rewrite H end;injection E as <- <-;reflexivity.
4:rewrite E;change ((r,tgo (compile s) book (compile_oracle s) t)=(r,set_code book t)).
all:try injection E as <- <-.
all:match goal with |-context [tgo _ _ _ ?y]=>assert(A:compile y=compile s)by cs_const;
assert(B:compile_oracle y=compile_oracle s)by cs_const;rewrite <-A,<-B,Qb63.tgo_self;reflexivity end.

Qed.
End Marks.
End QdKP.

Module Qc57.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import clock.
Import QdKP.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Definition toll p b:=match p with wordLang.Tick=>0|_=>b end.
Lemma basic_bound p b s l nr ex co br post:primitive_price p=Some b ->supported p=true ->
forall r t,wordSem.evaluate(p,s)=(r,t) ->short r /\
2*toll p b+due nr ex co br post r+wordSem.clock t<=fee l premium p nr ex co br post+wordSem.clock s.
Proof.
intros P S;destruct p;try discriminate P;cbn[toll];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as <-;cbn [fee];cbn[supported]in S;try apply N.eqb_eq in S;wev E.
all: repeat match type of E with
| context [if ?d then _ else _]=>destruct d eqn:?
| context [match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as <- _;cbn[due short];intuition lia].
all:try solve[injection E as <- <-;cbn[due short];split;[auto|];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as <- <-;cbn[due short];split;[auto|];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
| context [if ?d then _ else _]=>destruct d eqn:?
| context [match ?v with _=>_ end]=>destruct v eqn:?
| context [wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
| context [wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
| context [wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
| context [wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as <- _;cbn[due short];intuition lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due short];intuition lia.
Qed.

Lemma basic_paid ac l p b s nr ex co br post:primitive_price p=Some b ->supported p=true ->
wordSem.code s=fromAList measured_words ->paid ac l p s nr ex co br post.
Proof.
intros P S D r t E G.
destruct(basic_bound _ _ _ (2*N.of_nat l) nr ex co br post P S _ _ E)as[H L].
split;[exact H|];exists 0,(toll p b);split;[|exact L].
intros pad. assert(M:mark l p=p)by(destruct p;try discriminate;reflexivity).
rewrite M;split.
- exact(evaluate_add_clock pad p (wordSem.set_code book s) r (wordSem.set_code book t)
(conj(primitive_book _ _ _ _ _ P D E)(proj2 G))).
- destruct p;try discriminate P;try apply tick_free;apply primitive_simulation;exact P.
Qed.
End Credit.
End Qc57.

Module Qc58.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import QbTR.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Lemma loop_paid ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in let h:=v+a-1 in
fee a premium p nr ex h post h<=v ->
(forall x,wordSem.cut_state (names,LN) s=Some x ->paid ac l p x nr ex h post h) ->
(forall x r u,wordSem.cut_state (names,LN) s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac l (wordLang.Loop names p en) (wordSem.dec_clock u) nr ex co br post) ->
paid ac l (wordLang.Loop names p en) s nr ex co br post.
Proof.
intros a v h P B H z y Run G;rewrite wev_loop in Run.
destruct(wordSem.cut_state(names,LN)s)as[x|]eqn:X;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity].
destruct(wordSem.evaluate(p,x))as[r u]eqn:E.
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as <- _;destruct G;contradiction).
destruct(B _ eq_refl _ _ E G1)as[Sh[d[b[T L]]]].
pose proof(prefix _ _ _ _ _ _ _ l T)as A.
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx.
change(2*(d+b)+due nr ex h post h r+wordSem.clock u<=fee a premium p nr ex h post h+wordSem.clock x)in L.
cbn[mark fee];fold a v.
destruct(wordSem.cont_loop r)eqn:Cont.
- destruct(wordSem.clock u=?0)eqn:Z;[injection Run as <- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
destruct(H _ _ _ eq_refl E Cont Z _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat l+d+e),(b+j);split.
+ exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A Cont Z U).
+ assert(Q:due nr ex h post h r=h)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
cbn[fee]in V;fold a v in V;change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;
unfold h,a in *;lia.
- destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
+ apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity].
injection Run as <- <-;split;[exact Logic.I|];exists(N.of_nat l+d),b;split.
* eapply QbTR.last;[exact X|exact A|exact Cont|];cbn;auto.
* pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in *;unfold a in *;lia.
+ injection Run as <- <-.
assert(Q:short(wordSem.exit_loop r) /\due nr ex co br post (wordSem.exit_loop r)=due nr ex h post h r).
{ destruct r as[[| |bn|cn| | | |]|];try discriminate;cbn [short]in Sh;try subst bn;try subst cn;try discriminate;cbn[short due];auto. }
split;[exact(proj1 Q)|];exists(N.of_nat l+d),b;split.
* eapply QbTR.last;[exact X|exact A|exact Cont|];rewrite D;auto.
* rewrite(proj2 Q);unfold a in *;lia.
Qed.
End Credit.
End Qc58.

Module Qc59.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Import QaTv.
Import QaXs.
Section Branch.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : wordSem.state a (N*c) ffi_t) (t : stackSem.state a c ffi_t).
Lemma priced_branch left right ac c1 c2 s k f f' lens (T : stackSem.state a c ffi_t) bs n bs1 n1 bs2 n2 q1 q2 (b : bool) res s1 :
(b=true ->bounded_goal left ac (c1, s)) -> (b=false ->bounded_goal right ac (c2, s)) ->
wordSem.evaluate (if b then c1 else c2, s) = (res, s1) -> res <> SOME wordSem.Error ->
state_rel ac k f f' s T lens 0 ->
is_true (post_alloc_conventions k c1) -> is_true (post_alloc_conventions k c2) ->
is_true (flat_exp_conventions c1) -> is_true (flat_exp_conventions c2) ->
comp ac false c1 (bs, n) (k, (f, f')) = (q1, (bs1, n1)) ->
comp ac false c2 (bs1, n1) (k, (f, f')) = (q2, (bs2, n2)) ->
LENGTH (append bs) <= n -> n - LENGTH (append bs) <= LENGTH (bitmaps T) ->
is_true (isPREFIX (append bs2) (DROP (n - LENGTH (append bs)) (bitmaps T))) ->
get_labels q1 SUBSET loc_check (code T) -> get_labels q2 SUBSET loc_check (code T) ->
wordLang.max_var c1 < 2 * f' + 2 * k -> wordLang.max_var c2 < 2 * f' + 2 * k ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=(if b then left else right) /\ evaluate (if b then q1 else q2, set_clock (clock T + ck) T) = (res1, t1) /\
comp_res ac k f f' s res s1 t1 res1 lens.
Proof.
intros IH1 IH2 Hev Hres H Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hb1 Hb2 Hpre Hl1 Hl2 Hm1 Hm2.
pose proof (comp_IMP_isPREFIX _ _ _ _ _ _ _ Ec2) as Hp. cbn [FST fst] in Hp.
destruct (comp_IMP_LENGTH _ _ _ _ _ _ _ (conj Ec1 Hb1)) as [HL1 HE1]. cbn [FST SND fst snd] in HL1, HE1.
destruct b.
- apply (IH1 eq_refl k f f' res s1 T bs n bs1 n1 q1 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp1|]. split; [exact Hf1|].
split; [exact Ec1|]. split; [exact Hb1|]. split; [exact Hb2|].
split; [eapply isPREFIX_TRANS; split; eassumption|]. split; [exact Hl1|exact Hm1].
- apply (IH2 eq_refl k f f' res s1 T bs1 n1 bs2 n2 q2 lens).
split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [exact Hp2|]. split; [exact Hf2|].
split; [exact Ec2|]. split; [exact HL1|]. split; [lia|].
split; [rewrite <- HE1; exact Hpre|]. split; [exact Hl2|exact Hm2].
Qed.


Definition choice cmp r ri s : option bool :=
match wordSem.get_var r s,wordSem.get_var_imm ri s with
| Some x,Some y=>wordSem.word_cmp cmp x y
| _,_=>None end.
Lemma branch_simulation ac cmp r1 ri c1 c2 s left right :
(choice cmp r1 ri s=Some true ->bounded_goal left ac (c1,s)) -> (choice cmp r1 ri s=Some false ->bounded_goal right ac (c2,s)) ->
bounded_goal (branch_grade cmp r1 ri s left right) ac (wordLang.If cmp r1 ri c1 c2,s).
Proof.
intros IH1 IH2. goal_intro. unfold branch_grade.
wev Hev.
destruct (wordSem.get_var r1 s) as [x|] eqn:Ex; [|injection Hev as <- _; congruence].
destruct (wordSem.get_var_imm ri s) as [y|] eqn:Ey; [|injection Hev as <- _; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Ecmp; [|injection Hev as <- _; congruence].
unfold choice in IH1,IH2;rewrite Ex,Ey,Ecmp in IH1,IH2.
pose proof (fun (E:b=true)=> IH1 (f_equal (@Some bool) E)) as Left.
pose proof (fun (E:b=false)=> IH2 (f_equal (@Some bool) E)) as Right.
assert (Hevb : wordSem.evaluate (if b then c1 else c2, s) = (res, s1)) by (destruct b; exact Hev).
destruct (pac_if _ _ _ _ _ _ Hpac) as (He1 & Hei & Hp1 & Hp2).
cbn [flat_exp_conventions] in Hflat. apply andb_prop in Hflat as [Hf1 Hf2].
cbn [wordLang.max_var] in Hmax. rewrite max3_lt_iff in Hmax. destruct Hmax as (Hmr & Hm1 & Hm2).
cbn [comp] in Hcomp.
destruct (wReg1 r1 (k, (f, f'))) as [x1 r'] eqn:Ew1.
destruct (comp ac false c1 (bs, n) (k, (f, f'))) as [q1 [bs1 n1]] eqn:Ec1.
destruct (comp ac false c2 (bs1, n1) (k, (f, f'))) as [q2 [bs2 n2]] eqn:Ec2.
assert (Hlab' : forall X : prog a, get_labels X SUBSET loc_check (code t) ->
forall t', is_true (sptree.subspt (code t) (code t')) -> get_labels X SUBSET loc_check (code t'))
by (intros X HX t' Hs z Hz; apply (loc_check_SUBSET _ _ Hs), HX, Hz).
destruct ri as [r|imm].
- destruct (wReg2 r (k, (f, f'))) as [x2 nn] eqn:Ew2. injection Hcomp as <- <- <-.
cbn [wordSem.get_var_imm] in Ey.
destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
destruct (evaluate_wStackLoad_wReg2 ac k f f' r x2 nn s T1 lens y) as (T2 & E2 & Hc2 & HB2 & HT2 & HL2 & HS2 & HR2 & _ & G2);
[split; [exact Ew2|]; split; [apply Hei; reflexivity|]; split; [exact Ey|exact HT1]|].
rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1]. pose proof (evaluate_mono _ _ _ _ E2) as [_ Hcd2].
edestruct (priced_branch left right ac c1 c2 s k f f' lens T2 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT2 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
+ rewrite <- HB2, HB1. exact Hbs2.
+ rewrite <- HB2, HB1. exact Hpre.
+ apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
+ apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). apply (subspt_trans _ _ _ (conj Hcd1 Hcd2)).
+ exact Hm1.
+ exact Hm2.
+ exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite wStackLoad_append, (load_clock _ _ _ _ _ E1), (load_clock _ _ _ _ _ E2), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite (HR2 r' Hr'k), G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
rewrite G2, Ecmp. rewrite Hc1, Hc2 in *. destruct b; exact Eq.
- cbn [wordSem.get_var_imm] in Ey. injection Ey as <-.
destruct (valid_imm ac (inr cmp) imm) eqn:Ev; injection Hcomp as <- <- <-.
+ destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s t lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact H]|].
rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
edestruct (priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1. exact Hbs2.
* rewrite HB1. exact Hpre.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_introl Hx0))). exact Hcd1.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror Hx0))). exact Hcd1.
* exact Hm1.
* exact Hm2.
* exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite (load_clock _ _ _ _ _ E1), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm].
rewrite Ecmp. rewrite Hc1 in *. destruct b; exact Eq.
+ cbn [fst] in *.
destruct (evaluate_const_inst ac k f f' s t lens 0 imm H) as (T0 & E0 & Hc0 & HT0 & HL0 & HS0' & G0).
destruct (evaluate_wStackLoad_wReg1 ac k f f' r1 x1 r' s T0 lens x) as (T1 & E1 & Hc1 & HT1 & HL1 & HS1 & HB1 & HR1 & Hr'k & G1);
[split; [exact Ew1|]; split; [exact He1|]; split; [exact Ex|exact HT0]|].
cbn [get_labels] in Hlab. rewrite get_labels_wStackLoad in Hlab. cbn [get_labels] in Hlab.
pose proof (evaluate_mono _ _ _ _ E0) as [HB0 Hcd0]. pose proof (evaluate_mono _ _ _ _ E1) as [_ Hcd1].
assert (HB0' : bitmaps T0 = bitmaps t) by (rewrite ev_inst, inst_const in E0; injection E0 as <-; reflexivity).
edestruct (priced_branch left right ac c1 c2 s k f f' lens T1 bs n bs1 n1 bs2 n2 q1 q2 b res s1 Left Right Hevb Hres HT1 Hp1 Hp2 Hf1 Hf2 Ec1 Ec2 Hbs1)
as (ck & t1 & res1 & bound & Eq & HR).
* rewrite HB1, HB0'. exact Hbs2.
* rewrite HB1, HB0'. exact Hpre.
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_introl Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
* apply (Hlab' _ (fun x0 Hx0 => Hlab x0 (or_intror (or_intror Hx0)))). apply (subspt_trans _ _ _ (conj Hcd0 Hcd1)).
* exact Hm1.
* exact Hm2.
* exists ck, t1, res1. split; [exact bound|]. split; [|exact HR].
rewrite ev_seq, evaluate_const_inst_clock, E0. cbn [PAIR_MAP I FST SND fst snd].
rewrite (load_clock _ _ _ _ _ E1), ev_if.
unfold stackSem.get_var in *. stk_fields. rewrite G1. cbn [get_var_imm]. unfold stackSem.get_var. stk_fields.
pose proof (HR1 (k + 1) ltac:(lia)) as G0'. unfold stackSem.get_var in G0'. rewrite G0', G0.
rewrite Ecmp. rewrite Hc0, Hc1 in *. destruct b; exact Eq.
Qed.

End Branch.
End Qc59.

Module Qc6a.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import Qc59.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).
Lemma if_paid ac l cmp reg ri p q s nr ex co br post:
paid ac l p s nr ex co br post ->paid ac l q s nr ex co br post ->
paid ac l (wordLang.If cmp reg ri p q) s nr ex co br post.
Proof.
intros P Q r u R G;wev R.
destruct(wordSem.get_var reg s)as[x|]eqn:X;[destruct(wordSem.get_var_imm ri s)as[y|]eqn:Y|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|]eqn:Z;
try solve[injection R as <- _;exfalso;apply(proj1 G);reflexivity].
all:first[destruct(P _ _ R G)as[H[d[b[T L]]]]|destruct(Q _ _ R G)as[H[d[b[T L]]]]];
split;[exact H|];exists d,b;split;[|cbn[fee];lia];intro pad;destruct(T pad)as[A B].
all:assert(A1:wordSem.get_var reg (shift(d+pad)s)=Some x)by exact X;
assert(A2:wordSem.get_var_imm ri (shift(d+pad)s)=Some y)by exact Y;
cbn[mark];split;[rewrite wordSem.evaluate_eqn;cbn[wordSem.evaluate_body];rewrite A1,A2,Z;exact A|].
all:pose proof(Qc59.branch_simulation ac cmp reg ri (mark l p)(mark l q)(shift(d+pad)s)b b)as U;
unfold branch_grade,choice in U;rewrite A1,A2,Z in U;apply U;intro;first[exact B|discriminate].
Qed.
End Credit.
End Qc6a.

Module QdKQ.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import Qc56 Qc57 Qc58 Qc6a.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition valid (code:num_map(N*wordLang.prog 64)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true /\ pair premium i q=premium(Some i) /\ checked (local i) premium q C 0 0 0 0=true /\ checked (local i) premium q 0 C 0 0 0=true /\ checked (local i) premium q 0 0 0 0 0=true.
Lemma rows:valid(fromAList measured_words).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff in H;destruct H as[[[[A B] D] E] G];apply bool_decide_spec in B;tauto.
Qed.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported primitive_price]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o0;try discriminate;destruct o as [[vs [live [ret labels]]]|],o1 as [[v [handler [l1 l2]]]|];try discriminate.
all:try apply Bool.andb_true_iff in B as [L R];repeat split;try discriminate;first[apply IH;assumption|exact Logic.I].
- apply Bool.andb_true_iff in B as [L R];split;apply IH;assumption.
- apply Bool.andb_true_iff in B as [L R];split;apply IH;assumption.
- apply IH;exact B.
Qed.
Lemma stable p s r u:valid(wordSem.code s) ->supported p=true ->wordSem.evaluate(p,s)=(r,u) ->wordSem.code u=wordSem.code s.
Proof.
intros tab P Run;symmetry;eapply no_install_evaluate_const_code;split;[exact Run|].
split;[apply support_no_install;exact P|].
intros i n q L;apply support_no_install;exact(proj1(tab i n q L)).
Qed.
Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state; destruct (wordSem.cut_env _ _); [|discriminate]; intros E; injection E as <-; reflexivity. Qed.
Variable l:nat.
Variables nr ex co br post:N.
Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->checked (2*N.of_nat l) premium(wordLang.Call ret dest args h) nr ex co br post=true ->
call_follow ret h r u=Some(q,y) ->supported q=true /\ checked (2*N.of_nat l) premium q nr ex co br post=true.
Proof.
destruct dest;[|destruct ret as[[vs [live [ql labels]]]|];discriminate].
destruct ret as [[vs [live [p labels]]]|],h as[[v [handler lab]]|],r as[[| | | | | | |]|];
cbn[call_follow supported checked];try solve[intros;discriminate].
all:repeat match goal with |-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u) end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];apply Bool.andb_true_iff in L;injection E as <- _;tauto.
Qed.
End Credit.
End QdKQ.

Module QdKR.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import QaYL QaXt QaXs QaXr Qa0b Qa1o QaTv.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa3N.
Import code.
Import Qbue QaRq QbqT QbeS.
Import Qbxq.
Import QdKQ Qc56 Qc57 Qc58 Qc6a.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Lemma child_credit ret dest args h s p x :
supported(wordLang.Call ret dest args h)=true ->call_child ret dest args h s=Some(p,x) ->
exists idx n, lookup idx (wordSem.code s)=Some(n,p) /\ Some idx=dest.
Proof.
intros Supp C. destruct (child_fields _ _ _ _ _ _ _ C) as (_ & _ & i & n & L).
destruct dest as [d|].
- unfold call_child in C. destruct (wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct (lookup d (wordSem.code s)) as [[m q]|] eqn:E; [|discriminate].
destruct (LENGTH _ =? m); [|discriminate].
destruct ret as [[vs [live rest]]|]; cbn in C.
+ destruct (wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m; split; [exact E|reflexivity].
+ injection C as <- _. exists d,m; split; [exact E|reflexivity].
- destruct ret as[[vs [live [ql labels]]]|];discriminate.
Qed.
Theorem word_credit ac cap:forall p l s nr ex co br post,
wordSem.clock s<=cap -> wordSem.code s=fromAList measured_words ->supported p=true ->checked (2*N.of_nat l) premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros lev st nr ex co br post Lim Code Supp Loop;
assert(Tab:valid(wordSem.code st))by(rewrite Code;exact rows);
try solve[eapply basic_paid;[reflexivity|exact Supp|exact Code]|discriminate Supp].
- destruct dest as[idx|];[|destruct ret as[[vs [live [ql labels]]]|];discriminate]. apply paid_call;[exact Code|exact Supp| |].
+ intros q x r u Call NZ Run Good;destruct(child_fields _ _ _ _ _ _ _ Call)as(E & T & _).
destruct(child_credit _ _ _ _ _ _ _ Supp Call)as(i & n & Look & Le).
destruct(Tab _ _ _ Look)as(Q & Price & Q1 & Q2 & Q3).
injection Le as <-;rewrite rounds_price in Q1,Q2,Q3.
eapply charged_child;[exact Price| | | |exact Run|exact Good];
apply(lower (wordSem.clock x));try lia;try assumption;now rewrite E.
+ intros b x r u q y Call NZ Run Follow.
destruct(child_fields _ _ _ _ _ _ _ Call)as(E & T & i & n & Look).
destruct(continuation lev nr ex co br post _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(follow_fields _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(lower (wordSem.clock y));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U (proj1(Tab _ _ _ Look)) Run),E.
- cbn[supported checked]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Loop as[X1 X2].
apply seq_paid;[apply IHp1;try assumption;lia|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;try assumption;try lia;now rewrite(stable _ _ _ _ Tab A E).
- cbn[supported checked]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B];apply Bool.andb_true_iff in Loop as[X1 X2].
apply if_paid;[apply IHp1|apply IHp2];try assumption;lia.
- cbn[supported]in Supp;pose proof Loop as L;cbn[checked]in L;apply Bool.andb_true_iff in L as[L1 L2];apply N.leb_le in L1;apply loop_paid;[exact L1| |].
+ intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+ intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(lower (wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(wordSem.code u=fromAList measured_words);now rewrite(stable _ _ _ _ T Supp E),(cut_code _ _ _ X).
Qed.
End Credit.
End QdKR.

Module Qc6b.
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
Import wordLang (word_loc, Word, Loc).
Import wordSem (stack_frame, StackFrame).
Open Scope N_scope.
Import llist.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_semantics.
Import Qbue QaRq QbqT Qbxq QdKR.
Section Run.
Context {c ffi_t:Type}.
Theorem priced_entry : forall ac start (s : wordSem.state 64 (N * c) ffi_t) k res s1 (t : stackSem.state 64 c ffi_t) lens,
wordSem.code s=fromAList measured_words -> charge (premium (Some start)) 0 0<=8192 ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
good res /\ (forall d,state_rel ac k 0 0 (shift d s) (set_clock(clock t+d)t) lens 0) ->
exists ck (t1 : stackSem.state 64 c ffi_t) res1,
2*ck<=wordSem.clock s+8192 /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word 64) <> n2w 0 /\ (n2w 2 : word 64) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero (Hev & Hres & H).

destruct (word_credit ac (wordSem.clock s) (wordLang.Call None (Some start) [0] None) O s 0 0 0 0 0 (N.le_refl _) price eq_refl eq_refl _ _ Hev Hres) as (_ & d & b & T & L).
specialize(T 0);rewrite N.add_0_r in T;destruct T as [Run B].
specialize(H d);pose proof H as HS;sr_destr HS.
cbn[fee] in L.
assert(Bound:2*(d+b)<=wordSem.clock s+8192)by lia.
destruct (B k 0 0 res (shift 0 s1) (set_clock(clock t+d)t) Nil (LENGTH (bitmaps t)) Nil
(LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Run|]. split; [exact (proj1 Hres)|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [QbeS.mark wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists (d+ck), t1, res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [rewrite N.add_assoc;exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct (decide (OPTION_MAP compile_result res = res1)) as [E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by (intros C; exact (C E)).
replace (wordSem.clock s1) with (wordSem.clock (shift 0 s1)) by (change(wordSem.clock s1+0=wordSem.clock s1);lia).
destruct res as [[x ys|x y|bn|cn| | |fe|]|];
first [ exact HR
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ (proj1 HR))
| destruct HR as (l0 & l & HR0 & _); exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qc6b.

Module QdKS.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiQ QaGF.



Import FrontendWords.
Import QaPC QbgS.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa0a Qbn9.



Import QbqW QbqX.

Import stackSem.
Import Qbuh Qbui Qboa ExactAllocation.

Import Qbxu QaGG Qbxv AllocationInit Qbxw.



Import QaM2 QbBc.



Import Qa7U.
 
Import QbiR Qb6Z QbZR.
Import QaZ9 QaUd QbgO QaRq.
Import QbeS QaYK Qc6b.
Lemma metered_entries : allocation_entries QaYK.raw=true.
Proof. vm_compute;reflexivity. Qed.
Theorem stack_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
state_rel.state_rel ac regs 0 0 (wordSem.set_code book w) t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, 2*fuel<=3*n+8192 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost
as (k & r & u & bound & run & answer & obs).
change (wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k allocated)=(r,u)) in run.
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
assert (good : Qbxq.good r) by (split;[exact ok|intros ->;exact answer]).
destruct (safe _ _ _ run) as (mx & depth & fits).
destruct (Qc6b.priced_entry ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
eq_refl ltac:(vm_compute;discriminate) (conj run (conj good (fun d:N=>comp_semantics.state_rel_with_clock _ _ _ _ _ _ (k+d) related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (2*extra<=k+8192) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.
End QdKS.

Module QcIC.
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
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, LN, lookup, domain, fromAList, toAList, insert, union, subspt).
Open Scope N_scope.

Import stack_rawcallProof.
Import Qb60.
Import Qcr1.
Definition finished {a}(r:option(result a)):=r<>Some TimeOut /\r<>Some(Halt(Word(n2w 2))).
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t : state a c ffi_t.
Definition allowance (b:bool)(r:option(result a)):N:=if b && negb(bad_fun_return r) then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct (_ && _);lia. Qed.
Lemma known_regs (s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N (word_loc a)) p:valid sizes s -> find_code d rr (code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(known_func sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(known_func sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space (t : state a c ffi_t) : set_stack_space (stack_space t) t=t.
Proof. destruct t; reflexivity. Qed.
Lemma related_clock i s t : state_rel i s t -> clock t=clock s.
Proof. intros (cd & _ & -> & _); reflexivity. Qed.
Ltac raw_bound := lia.
Definition raw_post (b:bool) (i : spt N) (r : option (result a)) (s1 t : state a c ffi_t) (q : prog a) : Prop :=
exists ck t1 k1,
ck=0 /\ state_rel i s1 t1 /\
evaluate (q, set_clock (clock t + ck) t) = (r, set_stack_space k1 t1) /\
(r <> SOME TimeOut /\ r <> SOME (Halt (Word (n2w 2))) -> k1 = stack_space t1).

Lemma simple_price b i (p : prog a) s t r s1 :
simple p = true -> evaluate (p, s) = (r, s1) -> state_rel i s t -> raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct (state_rel_inv _ _ _ Hr) as (c0 & -> & Hr').
destruct (evaluate_simple_set_code p s r s1 c0 Hs He) as [Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r, set_clock_clock, E. f_equal.
- intros _; reflexivity.
Qed.
Lemma same_code_price b i (q : prog a) s s1 c0 r :
state_rel i s (set_code c0 s) -> code s1 = code s ->
evaluate (q, set_code c0 s) = (r, set_code c0 s1) ->
raw_post b i r s1 (set_code c0 s) q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact (state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r, set_clock_clock, E. reflexivity.
- intros _; reflexivity.
Qed.
Theorem raw_simulation : forall (x : prog a * state a c ffi_t) t i r s1,
evaluate x = (r, s1) -> r <> SOME Error -> finished r -> state_rel i (snd x) t -> forall b, valid sizes (snd x) -> legal sizes b (fst x)=true ->
raw_post b i r s1 t (comp_top i (fst x)) /\ raw_post b i r s1 t (comp i (fst x)).
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Clean Hrel b V Legal; cbn [fst snd] in *.
destruct (simple p) eqn:Hs.
{ destruct (simple_comp i p Hs) as [E1 E2]; rewrite E1, E2; split; eapply simple_price; eauto. }
destruct p; try discriminate Hs; cbn [legal] in Legal.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct o as [[rh [lr [l1 l2]]]|].
2: {  
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (Call NONE s0 o0)) by (split; exact G).
destruct (find_code s0 (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct (find_code_rel _ _ _ _ _ _ Hr' Ef) as (i' & Oi' & Ef').
destruct (negb (bool_decide (o0 = NONE))) eqn:Eh; [injection He as <- <-; congruence|].
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode. rewrite Ef', Eh, Ez; reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s) (Call NONE s0 o0, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Clean Hd true V (known_regs s _ _ _ V Ef)) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', Eh, clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite fix_clock_evaluate, E, Eb. reflexivity. }
set (h' := match o0 with None => None | Some (p2, (k1, k2)) => Some (comp i p2, (k1, k2)) end).
enough (G : raw_post b i r s1 (set_code cd s) (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h'))
by (assert (Hc : comp i (Call (Some (rh, (lr, (l1, l2)))) s0 o0) =
Call (Some (comp i rh, (lr, (l1, l2)))) s0 h')
by (subst h'; destruct o0 as [[? [? ?]]|]; reflexivity);
cbn [comp_top]; rewrite Hc; split; exact G).
destruct (find_code s0 (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
destruct (find_code_rel _ _ _ _ _ _ Hr' Ef) as (i' & Oi' & Ef').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode. rewrite Ef', Ez; reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock (set_var lr (Loc l1 l2) s))) as [res s2] eqn:Ev.
assert (Hres : res <> SOME Error) by (intros ->; injection He as <- <-; congruence).
assert (Hcs : clock (dec_clock (set_var lr (Loc l1 l2) s)) < clock s)
by (unfold dec_clock; rewrite clock_set_clock'; change (clock (set_var lr (Loc l1 l2) s)) with (clock s); lia).
assert (Hlt : eval_lt (prog0, dec_clock (set_var lr (Loc l1 l2) s)) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s))
by (apply eval_lt_clock; exact Hcs).
assert (Hd : state_rel i' (dec_clock (set_var lr (Loc l1 l2) s)) (set_code cd (dec_clock (set_var lr (Loc l1 l2) s))))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s2 Ev Hres ltac:(split;intros ->;injection He as <- <-;destruct Clean;congruence) Hd true V (known_regs s _ _ _ V Ef)) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
cbn [fst FST] in E; autorewrite with stkcode in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (O2 : state_ok i (code s2))
by (apply (state_ok_mono _ (code (dec_clock (set_var lr (Loc l1 l2) s)))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))]).
assert (R' : state_rel i s2 t1) by (apply (state_rel_reindex i'); [exact R|exact O2]).
 
assert (Tcall : forall ck', evaluate (Call (Some (comp i rh, (lr, (l1, l2)))) s0 h',
set_clock (clock (set_code cd s) + ck') (set_code cd s)) =
match evaluate (comp_top i' prog0, set_code cd (set_clock (clock (dec_clock (set_var lr (Loc l1 l2) s)) + ck')
(dec_clock (set_var lr (Loc l1 l2) s)))) with
| (SOME (Result x), s3) =>
if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s3) else evaluate (comp i rh, s3)
| (SOME (Exception x), s3) =>
match h' with
| NONE => (SOME (Exception x), s3)
| SOME (h, (l1, l2)) => if negb (bool_decide (x = Loc l1 l2)) then (SOME Error, s3) else evaluate (h, s3)
end
| (NONE, s3) => (SOME Error, s3)
| (SOME (Break _), s3) => (SOME Error, s3)
| (SOME (Continue _), s3) => (SOME Error, s3)
| (res, s3) => (res, s3)
end).
{ intros ck'. rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite regs_set_clock, Ef', clock_set_clock'.
replace (clock s + ck' =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as [[x|x|n|n|w| |f|]|]; try (injection He as <- <-; congruence); try congruence.
+  
destruct (bool_decide (x = Loc l1 l2)) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (rh, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 o0, s)) by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr Clean R' b (valid_run sizes _ _ _ _ Ev V) (proj1 (andb_prop _ _ Legal))) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Result x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3, Ex. exact E2.
+  
subst h'. destruct o0 as [[h [k1' k2']]|]; cbn beta iota in He |- *.
* destruct (bool_decide (x = Loc k1' k2')) eqn:Ex; cbn [negb] in He; [|injection He as <- <-; congruence].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
rewrite with_stack_space in E.
assert (Hlt2 : eval_lt (h, s2) (Call (Some (rh, (lr, (l1, l2)))) s0 (Some (h, (k1', k2'))), s))
by (apply eval_lt_clock; lia).
destruct (IH _ Hlt2 _ i r s1 He Hr Clean R' b (valid_run sizes _ _ _ _ Ev V) (proj2 (andb_prop _ _ Legal))) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : SOME (Exception x) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall, E3. cbn beta iota. rewrite Ex. exact E2.
* injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+   injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+   injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
+   injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R'|split; [|exact K]].
rewrite Tcall, E. reflexivity.
-  
pose proof (andb_prop _ _ (proj2(andb_prop _ _ Legal)))as [LeftP RightP].
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p1, s)) as [res s'] eqn:Ev.
assert (Hlt1 : eval_lt (p1, s) (Seq p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (GA : raw_post b i r s1 (set_code cd s) (Seq (comp i p1) (comp i p2))).
{ destruct res as [res0|].
- injection He as <- <-.
destruct (IH _ Hlt1 _ i _ _ Ev Hr Clean Hr' b V LeftP) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1; split; [raw_bound|]. split; [exact R|split; [|exact K]].
cbn [FST fst] in E. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E. reflexivity.
- destruct (IH _ Hlt1 _ i NONE s' Ev ltac:(discriminate) ltac:(split;discriminate) Hr' b V LeftP) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
assert (Hk : k1 = stack_space t1) by (apply K; split; discriminate). subst k1.
cbn [FST fst] in E; rewrite with_stack_space in E.
pose proof (evaluate_clock _ _ _ _ Ev) as Hcl.
assert (Hlt2 : eval_lt (p2, s') (Seq p1 p2, s)).
{ destruct (N.eq_dec (clock s') (clock s)) as [Ec|Ec];
[right; split; [exact Ec|cbn [psize fst]; lia]|left; cbn [snd]; lia]. }
destruct (IH _ Hlt2 _ i r s1 He Hr Clean R b (valid_run sizes _ _ _ _ Ev V) RightP) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [FST fst] in E2.
exists (ck + ck2), t2, k2; split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : @NONE (result a) <> SOME TimeOut) by discriminate.
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3. exact E2. }
split; [cbn [comp_top]; exact GA|].
cbn [comp]; unfold comp_seq.
destruct (dest_case p1 p2) as [[k dest]|] eqn:Edc; [|exact GA].
destruct (sptree.lookup dest i) as [l|] eqn:Eli; [|exact GA].
apply dest_case_SOME in Edc as [-> ->]. clear GA Hlt1.
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (O _ _ Eli) as [q Eq].
destruct (L _ _ Eq) as (i' & Oi' & Eq'). cbn [comp_top comp] in Eq'.
 
rewrite evaluate_eqn in Ev; cbn [evaluate_body] in Ev.
destruct (use_stack s) eqn:Eus; cbn [negb] in Ev; [|injection Ev as <- <-; injection He as <- <-; congruence].
destruct (LENGTH (stack s) <? stack_space s + k) eqn:Elen;
[injection Ev as <- <-; injection He as <- <-; congruence|].
injection Ev as <- <-. apply N.ltb_ge in Elen.
 
rewrite evaluate_eqn in He; cbn [evaluate_body find_code] in He.
change (code (set_stack_space (stack_space s + k) s)) with (code s) in He.
rewrite Eq, (proj2 (bool_decide_spec (@NONE (prog a * (N * N)) = NONE)) eq_refl) in He. cbn [negb] in He.
change (clock (set_stack_space (stack_space s + k) s)) with (clock s) in He.
set (s'' := set_stack_space (stack_space s + k) s) in He.
assert (Hcd : forall X : state a c ffi_t, code X = cd -> sptree.lookup dest (code X) = SOME (Seq (StackAlloc l) (comp i' q)))
by (intros X ->; exact Eq').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-;destruct Clean;congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite (evaluate_eqn (Seq (StackAlloc l) q)) in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
rewrite (ev_stackalloc l (dec_clock s'') Eus) in He.
replace (stack_space (dec_clock s'')) with (stack_space s + k) in He by reflexivity.
destruct (stack_space s + k <? l) eqn:Ea.
{ cbn beta iota in He;cbn [bad_fun_return]in He;injection He as <- <-;destruct Clean;congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set (s3 := set_stack_space (stack_space s + k - l) (dec_clock s'')) in He.
destruct (evaluate (q, s3)) as [res2 s4] eqn:Eq3.
destruct (bad_fun_return res2) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hc3 : clock s3 = clock s - 1) by reflexivity.
assert (Hlt3 : eval_lt (q, s3) (Seq (StackFree k) (Call NONE (inl dest) NONE), s))
by (apply eval_lt_clock; rewrite Hc3; lia).
assert (Hd3 : state_rel i' s3 (set_code cd s3))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
pose proof(proj1 V _ _ Eq)as Safe.
unfold checked_func in Safe;cbn [legal] in Safe.
assert(BodyOk:legal sizes (negb(receives dest)) q=true).
{ destruct(receives dest);cbn in Safe|-*;repeat rewrite Bool.andb_true_iff in Safe;tauto. }
destruct (IH _ Hlt3 _ i' res2 s4 Eq3 Hr Clean Hd3 (negb (receives dest)) V BodyOk) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [FST fst] in E2. autorewrite with stkcode in E2.
assert (R2' : state_rel i s4 t2).
{ apply (state_rel_reindex i'); [exact R2|].
apply (state_ok_mono _ (code s3)); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Eq3))]. }
destruct (l =? k) eqn:E1; [apply N.eqb_eq in E1; subst l|destruct (l <? k) eqn:E2'].
+ exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
erewrite ev_rawcall by (apply Hcd; reflexivity).
replace (clock (set_clock (clock (set_code cd s) + ck2) (set_code cd s)) =? 0) with false
by (symmetry; apply N.eqb_neq; stk_fields; lia).
replace (dec_clock (set_clock (clock (set_code cd s) + ck2) (set_code cd s)))
with (set_code cd (set_clock (clock s3 + ck2) s3)).
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
+ apply N.ltb_lt in E2'.
exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context [evaluate (Seq (StackFree ?n) ?p2, ?X)] =>
rewrite (ev_seq_none _ p2 X _ (ev_stackfree n X Eus
ltac:(unfold set_clock, set_code; cbn [stack_space stack]; lia))) end.
erewrite ev_rawcall by (apply Hcd; reflexivity).
match goal with |- context [(clock ?X =? 0)] =>
replace (clock X =? 0) with false by (symmetry; apply N.eqb_neq; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [clock]; lia) end.
match goal with |- context [evaluate (comp i' q, dec_clock ?X)] =>
replace (dec_clock X) with (set_code cd (set_clock (clock s3 + ck2) s3)) end.
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
+ apply N.ltb_ge in E2'. assert (Hlk : k < l) by (apply N.eqb_neq in E1; lia).
exists ck2, t2, k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with |- context [evaluate (Seq (StackAlloc ?n) _, ?X)] =>
rewrite (ev_seq_none _ _ _ (set_stack_space (stack_space X - n) X))
by (rewrite ev_stackalloc by exact Eus;
replace (stack_space X <? n) with false by (symmetry; apply N.ltb_ge; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [stack_space]; lia);
reflexivity) end.
erewrite ev_rawcall by (apply Hcd; reflexivity).
match goal with |- context [(clock ?X =? 0)] =>
replace (clock X =? 0) with false by (symmetry; apply N.eqb_neq; unfold dec_clock, set_clock, set_code, set_stack_space; cbn [clock]; lia) end.
match goal with |- context [evaluate (comp i' q, dec_clock ?X)] =>
replace (dec_clock X) with (set_code cd (set_clock (clock s3 + ck2) s3)) end.
* rewrite E2, Eb; reflexivity.
* subst s3 s''; unfold dec_clock; apply state_eq_fields; stk_fields; try reflexivity; lia.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm r0 s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
cbn [comp_top comp].
destruct (wordSem.word_cmp c0 x y) as [[|]|] eqn:Ec; [| |injection He as <- <-; congruence];
[assert (Hlt : eval_lt (p1, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)
|assert (Hlt : eval_lt (p2, s) (If c0 n r0 p1 p2, s)) by (apply eval_lt_psize; cbn [psize]; lia)];
(destruct (IH _ Hlt (set_code cd s) i r s1 He Hr Clean Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto)) as [_ (ck & t1 & k1 & Bk1 & R & E & K)];
enough (G : raw_post b i r s1 (set_code cd s) (If c0 n r0 (comp i p1) (comp i p2))) by (split; exact G);
exists ck, t1, k1; split; [raw_bound|split; [exact R|split; [|exact K]]];
rewrite evaluate_eqn; cbn [evaluate_body];
rewrite get_var_set_clock, get_var_imm_set_clock, get_var_set_code, get_var_imm_set_code, Ex, Ey, Ec;
exact E).
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (Loop (comp i p))) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He; rewrite fix_clock_evaluate in He.
destruct (evaluate (p, s)) as [res s'] eqn:Ev.
assert (Hlt : eval_lt (p, s) (Loop p, s)) by (apply eval_lt_psize; cbn [psize]; lia).
assert (Hres : res <> SOME Error) by (intros ->; cbn in He; injection He as <- <-; congruence).
destruct (IH _ Hlt _ i res s' Ev Hres ltac:(split;intros ->;injection He as <- <-;destruct Clean;congruence) Hr' b V Legal) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
cbn [fst FST] in E.
assert(Ax:allowance b (exit_loop res)=allowance b res).
{ destruct res as[[| |n| | | | |]|];try reflexivity;cbn [exit_loop];destruct(n=?0);reflexivity. }
destruct (cont_loop res) eqn:Ecl.
2: { injection He as <- <-. exists ck, t1, k1. split; [raw_bound|]. split; [exact R|split].
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl; reflexivity.
- intros [H1 H2]; apply K; split; intros ->; [apply H1|apply H2]; reflexivity. }
assert(NoPay:allowance b res=0)by(destruct(cont_loop_IMP res Ecl)as[->| ->];destruct b;reflexivity).
assert (Hk : k1 = stack_space t1)
by (apply K; destruct (cont_loop_IMP res Ecl) as [->| ->]; split; discriminate).
subst k1. rewrite with_stack_space in E.
pose proof R as (cd1 & D1 & Et1 & O1 & L1).
destruct (clock s' =? 0) eqn:Ez.
{ injection He as <- <-. exists ck, (empty_env t1), (stack_space (empty_env t1)). split; [raw_bound|]. split; [|split].
- subst t1; rewrite empty_env_set_code; apply (state_rel_same_code _ _ _ _ R); reflexivity.
- rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E, Ecl.
replace (clock t1) with (clock s') by (subst t1; reflexivity). rewrite Ez, with_stack_space; reflexivity.
- intros [H _]; congruence. }
apply N.eqb_neq in Ez.
assert (Hcl : clock s' <= clock s) by exact (evaluate_clock _ _ _ _ Ev).
assert (Hlt2 : eval_lt (STOP (Loop p), dec_clock s') (Loop p, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i (dec_clock s') (dec_clock t1))
by (subst t1; rewrite dec_clock_set_code; apply (state_rel_same_code _ _ _ _ R); reflexivity).
destruct (IH _ Hlt2 _ i r s1 He Hr Clean Hd b (valid_run sizes _ _ _ _ Ev V) Legal) as [_ (ck2 & t2 & k2 & Bk2 & R2 & E2 & K2)].
cbn [fst FST] in E2; unfold STOP in E2; cbn [comp] in E2.
exists (ck + ck2), t2, k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert (Hnt : res <> SOME TimeOut) by (destruct (cont_loop_IMP res Ecl) as [->| ->]; discriminate).
pose proof (evaluate_add_clock ck2 _ _ _ _ (conj E Hnt)) as E3.
rewrite clock_set_clock', set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate, E3, Ecl, clock_set_clock'.
assert (Hc1 : clock t1 = clock s') by (subst t1; reflexivity).
replace (clock t1 + ck2 =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by lia. unfold STOP; exact E2.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (JumpLower n n0 n1)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (get_var n s) as [[x|]|] eqn:Ex; try (injection He as <- <-; congruence).
destruct (get_var n0 s) as [[y|]|] eqn:Ey; try (injection He as <- <-; congruence).
destruct (word_cmp Lower x y) eqn:Ec.
2: { injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode;
rewrite Ex, Ey, Ec; reflexivity. }
cbn [find_code] in He.
destruct (sptree.lookup n1 (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ El) as (i' & Oi' & El').
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite Ex, Ey, Ec.
cbn [find_code]; rewrite El', Ez; reflexivity. }
apply N.eqb_neq in Ez.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (prog0, dec_clock s) (JumpLower n n0 n1, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Clean Hd true V (known_func sizes s _ _ V El)) as [(ck & t1 & k1 & Bk1 & R & E & K) _].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite ?get_var_set_clock, Ex, Ey, Ec.
cbn [find_code]; rewrite El', clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (StoreConsts n n0 o)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (negb (use_store s)) eqn:E1; [injection He as <- <-; congruence|].
destruct (negb (use_alloc s) && IS_SOME o)%bool eqn:E2; [injection He as <- <-; congruence|].
destruct (check_store_consts_opt n n0 o (code s)) eqn:E3; cbn [negb] in He; [|injection He as <- <-; congruence].
destruct (store_const_sem n n0 s) as [r' s'] eqn:E4; injection He as -> ->.
apply same_code_price; [exact Hr'|apply (store_const_sem_const _ _ _ _ _ E4)|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode; rewrite E1, E2.
replace (check_store_consts_opt n n0 o cd) with true.
+ cbn [negb]; rewrite E4; reflexivity.
+ symmetry; destruct o as [m|]; [|reflexivity]. cbn [check_store_consts_opt] in E3 |- *.
apply bool_decide_spec in E3; apply bool_decide_spec.
destruct Hr' as (c1 & _ & Ec1 & _ & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ E3) as (i' & _ & ->). reflexivity.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (LocValue n n0 n1)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (classical_dec (loc_check (code s) (n0, n1))) as [Hl|]; [|injection He as <- <-; congruence].
injection He as <- <-.
apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
destruct (classical_dec (loc_check cd (n0, n1))) as [_|Hn]; [reflexivity|exfalso; apply Hn].
destruct Hr' as (c1 & D & Ec1 & _ & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct Hl as [[-> Hd]|(m & e & Hm & Hin)]; [left; split; [reflexivity|rewrite D; exact Hd]|].
right. destruct (L _ _ Hm) as (i' & _ & Hm'). exists m, (comp_top i' e); split; [exact Hm'|].
rewrite (proj2 (get_labels_comp i' e)); exact Hin.
-   discriminate Legal.
-  
destruct (state_rel_inv _ _ _ Hrel) as (cd & -> & Hr').
cbn [comp_top comp]; enough (G : raw_post b i r s1 (set_code cd s) (RawCall n)) by (split; exact G).
rewrite evaluate_eqn in He; cbn [evaluate_body] in He.
destruct (sptree.lookup n (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct (dest_Seq prog0) as [[x body]|] eqn:Eds; [|injection He as <- <-; congruence].
assert (prog0 = Seq x body) as -> by (destruct prog0; cbn in Eds; congruence).
pose proof Hr' as (c1 & D & Ec1 & O & L). apply (f_equal code) in Ec1; cbn in Ec1; subst c1.
destruct (L _ _ El) as (i' & Oi' & El'). cbn [comp_top] in El'.
destruct (clock s =? 0) eqn:Ez.
{ injection He as <- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite El'; cbn [dest_Seq]; rewrite Ez; reflexivity. }
apply N.eqb_neq in Ez.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ev.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
assert (Hlt : eval_lt (body, dec_clock s) (RawCall n, s))
by (apply eval_lt_clock; unfold dec_clock; rewrite clock_set_clock'; lia).
assert (Hd : state_rel i' (dec_clock s) (set_code cd (dec_clock s)))
by (apply (state_rel_reindex i); [apply (state_rel_same_code _ _ _ _ Hr'); reflexivity|exact Oi']).
destruct (IH _ Hlt _ i' res s' Ev Hr Clean Hd true V (proj2(andb_prop _ _ (proj2(andb_prop _ _ (known_func sizes s _ _ V El)))))) as [_ (ck & t1 & k1 & Bk1 & R & E & K)].
exists ck, t1, k1. split; [raw_bound|]. split; [|split; [|exact K]].
+ apply (state_rel_reindex i'); [exact R|].
apply (state_ok_mono _ (code (dec_clock s))); [exact O|exact (proj2 (evaluate_mono _ _ _ _ Ev))].
+ cbn [FST fst] in E; autorewrite with stkcode in E.
rewrite evaluate_eqn; cbn [evaluate_body]; autorewrite with stkcode.
rewrite El'; cbn [dest_Seq]; rewrite clock_set_clock'.
replace (clock s + ck =? 0) with false by (symmetry; apply N.eqb_neq; lia).
rewrite dec_clock_add by exact Ez. rewrite E, Eb. reflexivity.
Qed.

End Raw.
Theorem raw_entry {a c F} ds (s : state a c F) start k r u :
ALL_DISTINCT (MAP FST ds) -> code s=fromAList ds ->
valid (collect_info ds LN) s ->
evaluate (Call None (inl start) None,set_clock k s)=(r,u) -> r<>Some Error ->finished r ->
exists fuel v, fuel<=k /\
evaluate (Call None (inl start) None,set_clock fuel (set_code (fromAList (compile ds)) s))=(r,v) /\ ffi v=ffi u.
Proof.
intros HD Hc V E Hr Good.
set (i := collect_info ds LN).
assert (Hrel : state_rel i (set_clock k s) (set_clock k (set_code (fromAList (compile ds)) s))).
{ exists (fromAList (compile ds)). split; [|split; [reflexivity|split]].
- change (code (set_clock k s)) with (code s); rewrite Hc; apply domain_fromAList_compile.
- change (code (set_clock k s)) with (code s); rewrite Hc; apply state_ok_collect_info; exact HD.
- change (code (set_clock k s)) with (code s); rewrite Hc. intros n b Hn.
exists i; split; [apply state_ok_collect_info; exact HD|].
rewrite sptree.lookup_fromAList in Hn |- *. unfold compile; fold i.
rewrite ALOOKUP_MAP; cbv beta; rewrite Hn; reflexivity. }
destruct (raw_simulation i (Call NONE (inl start) NONE,set_clock k s) _ i r u E Hr Good Hrel false V eq_refl)
as [(ck & t1 & k1 & B & R & run & _) _].
exists (k+ck),(set_stack_space k1 t1). split; [lia|].
split; [exact run|]. destruct R as (cd & _ & -> & _); reflexivity.
Qed.
End QcIC.

Module QdKT.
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

Import QaC6.

Import QaEe.
Import QaMm QaER Qhx QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbiQ QaGF.



Import FrontendWords.
Import QaPC QbgS.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa0a Qbn9.



Import QbqW QbqX.

Import stackSem.
Import Qbuh Qbui Qboa ExactAllocation.

Import Qbxu QaGG Qbxv AllocationInit Qbxw.



Import QaM2 QbBc.



Import Qa7U.
 
Import QbiR Qb6Z QbZR.
Import QaZ9 QaUd QbgO QaRq.
Import QbeS.
Import QdKS QcIA QaYK.


Definition boosted_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList ds) co s.
Definition approved:=List.forallb (fun t=>Qb60.checked_func (stack_rawcall.collect_info ds LN) (fst t) (snd t)) ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f)) QaYK.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList QaYK.raw ->
(forall i, fst (snd (stackSem.compile_oracle s i))=[]) -> fixed_table s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L; apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with (x:=(idx,p)) in approved; [exact approved|exact L].
- intros i k p H; rewrite oracle in H; discriminate.
Qed.

Theorem guest_half_entry {c} (t : stackSem.state 64 c HostMemory) k r u :
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock k t)=(r,u) ->
r<>Some stackSem.Error -> QcIC.finished r ->
exists fuel v, fuel<=k /\ stackSem.evaluate (stackLang.Call None (inl first_name) None,
stackSem.set_clock fuel (stackSem.set_code (fromAList QaYK.raw) t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok good. rewrite <- QaYK.raw_eq.
eapply QcIC.raw_entry; [|exact code| |exact E|exact ok|exact good].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof approved_ok as G.
unfold approved in G;rewrite List.forallb_forall in G.
exact (G (d,p) H).
Qed.
Theorem raw_run_word {c} ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
stackSem.code t=fromAList ds ->
(forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->
state_rel.state_rel ac regs 0 0 (wordSem.set_code book w) t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=(3*n+8192)/2 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList QaYK.raw) t))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct (stack_run_word ac regs lens w t out events n rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
assert (good:QcIC.finished (OPTION_MAP gc.compile_result wr)).
{ clear -answer. destruct wr as [[| | | | | | |]|];try (split;discriminate);exact (False_rect _ answer). }
destruct (guest_half_entry t k _ u codeT Empty run ok good) as (fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
stackSem.code t=fromAList ds ->
let raw:=stackSem.set_code (fromAList QaYK.raw) t in
stack_allocProof.CI rest conf raw -> (forall i, fst(snd(stackSem.compile_oracle raw i))=[]) ->
state_rel.state_rel ac regs 0 0 (wordSem.set_code book w) t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=(3*n+8192)/2 /\
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stack_allocProof.tr rest gcfn conf (stackSem.regs raw) raw))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct (raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
destruct (allocation_entry rest gcfn conf raw first_name k _ u invariant (allocation_guest_table raw eq_refl oracle) run ok) as (v & exec & trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem renamed_run_word {c} co rename_oracle bm space nregs lens
(w:wordSem.state 64 (N*c) HostMemory) (s:stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
let oracle := (I ## (MAP (@stack_alloc.prog_comp 64) ## I)) ∘ co in
let removed := stack_namesProof.make_init guest_names (fromAList measured_removed) rename_oracle s in
let before := stack_removeProof.make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList QaYK.allocated) removed in
let t:=boosted_input co before in
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle QaYK.allocated removed ->
stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->
code s=fromAList metered -> compile_oracle s=(I ## (stack_names.compile guest_names ## I)) ∘ rename_oracle ->
~use_alloc s -> ~use_store s -> ~use_stack s ->
state_rel.state_rel ac nregs 0 0 (wordSem.set_code book w) t lens 0 -> wordSem.word_lang_safe_for_space allocated first_name ->
optimized_budget allocated out events n ->
exists fuel wr v, fuel<=(3*n+8192)/2+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set (raw:=stack_allocProof.make_init guest_data_conf (fromAList QaYK.raw) co before).
assert (CI:stack_allocProof.CI (stackSem.compile before) guest_data_conf raw).
{ apply allocation_invariant;[apply allocation_entries_sound,metered_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply initialized_bitmap_bound;[exact D|exact P]]. }
assert (restore:stack_allocProof.tr (stackSem.compile before) (gc_fun before) guest_data_conf (regs raw) raw=before).
{ apply allocation_reconstruct; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold guest_data_conf;rewrite QaYK.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert (raw_eq:set_code (fromAList QaYK.raw) t=raw).
{ unfold t,raw,boosted_input,stack_allocProof.make_init. reflexivity. }
destruct (allocated_stack_run_word guest_data_conf (stackSem.compile before) (gc_fun before) ac nregs lens w t out events n
eq_refl ltac:(rewrite raw_eq;exact CI) empty related safe cost)
as (k & wr & u & bound & exec & ans & obs).
rewrite raw_eq,restore in exec.
assert (ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ ans). }
assert (empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change (FST(SND((I ## (MAP (@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct (co i) as [cf [ds bits]] eqn:E; specialize (empty i); rewrite E in empty; cbn in empty;subst ds;reflexivity. }
destruct (renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)
as (v & run & trace).
exists (k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QdKT.

Module QdKU.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.



Import QaZ9 QaRq QaUd.
Import QbeS QaYK.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false stamped=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY (fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions (reg_count ac-(5+LENGTH (avoid_regs ac))) prg) stamped.
Proof. vm_compute;reflexivity. Qed.
End QdKU.

Module Qc6c.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import QaUd QaRq QbgP QcIs.
Import Qb62 QbeS QaYK QdKU.
Definition startup input ms:=stackSem.set_code (fromAList ds) (compiled_stack_start input ms).
Definition sizes (code:num_map (N*wordLang.prog 64)):=mapi
(fun (_:N) '(arg_count,prog0)=>FST(SND(word_to_stack.compile_prog ac false prog0 arg_count CompilerConfig.regs (Nil,0)))) code.
Lemma sizes_eq:sizes(fromAList measured_words)=sizes book.
Proof. vm_cast_no_check(eq_refl (sizes book)). Qed.
Local Opaque ds measured_words stamped compiled_stack_start.
Lemma restamp (t:stackSem.state 64 _ HostMemory) :
wordSem.set_code book (comp_semantics.make_init ac CompilerConfig.regs t (fromAList measured_words) word_oracle)=
comp_semantics.make_init ac CompilerConfig.regs (stackSem.set_code (fromAList ds) t) (fromAList stamped) word_oracle.
Proof.
unfold comp_semantics.make_init,wordSem.set_code.
pose proof sizes_eq as E;unfold sizes in E;rewrite E;reflexivity.
Qed.
Lemma init_flip (t:stackSem.state 64 _ HostMemory) (m:num_map (stackLang.prog 64)):
comp_semantics.init_state_ok ac CompilerConfig.regs t word_oracle ->
comp_semantics.init_state_ok ac CompilerConfig.regs (stackSem.set_code m t) word_oracle.
Proof. exact (fun h=>h). Qed.
Lemma bit_flip {c F} (t:stackSem.state 64 c F) m:
stackSem.bitmaps(stackSem.set_code m t)=stackSem.bitmaps t.
Proof. reflexivity. Qed.
Lemma relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0 (wordSem.set_code book (compiled_word_start input ms)) (startup input ms) [] 0.
Proof.
unfold compiled_word_start;rewrite restamp.
unfold startup. apply compiled_initial_relation.
rewrite stack_result_eq. split;[reflexivity|]. split;[reflexivity|].
split;[apply init_flip;exact (initial_word_invariant input ms R)|].
Local Transparent stamped measured_words.
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[|exact optimized_conventions].
rewrite bit_flip.
change (isPREFIX (fst Stack.stackResult) (stackSem.bitmaps(compiled_stack_start input ms))).
rewrite (installed_stack_bitmaps input ms R).
assert (E:fst Stack.stackResult=Artifacts.bitmaps) by (vm_compute;reflexivity).
rewrite E;apply isPREFIX_REFL.
Qed.
End Qc6c.

Module QcID.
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


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qavr QavP QaES QaFn QaGH QaGI QaIq.
Import QaI3.


Import QaRu QaGG.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaOI QaNM QaI8.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaUh QaWc QaM2 QaXv.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa2E.


Import Qa9O.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import Qbc0.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbeZ Qa9K QaER QaGF QaPC.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbe0 Qboe QS9 Qa9N Qo0 Qak Qhx Qa0a Qa7U.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbiR.

Import QbqY QbJw QbpQ QbDk QblA.


 
Import Qb66 QcIz QdKJ QdKL Qb62 QcIu QaRq QbeS QaYK QdKT Qc6c.
Local Transparent stack_allocProof.make_init.
Lemma boost_eq {c F} co (s:stackSem.state 64 c F):
boosted_input co s=stackSem.set_code (fromAList QaYK.ds) (guest_raw_input co s).
Proof. reflexivity. Qed.
Local Opaque stack_allocProof.make_init.
Definition word_inputs n : Prop := forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall ms, target_state_rel riscvTarget bootstrapEndpoint ms ->
optimized_budget (compiled_word_start input ms) out events n.
Theorem word_renamed_runs : forall n,word_inputs n -> renamed_run_budget ((3*n+8192)/2+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize (cost input gas out events src covered ms R).
set (w:=compiled_word_start input ms).
assert (restored:wordSem.set_code (fromAList measured_words) w=compiled_word_start input ms) by reflexivity.
pose proof cost as witness. destruct witness as (k & r & u & bound & E & outcome & trace).
assert (safe:wordSem.word_lang_safe_for_space (compiled_word_start input ms) bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert (goal:exists fuel wr v, fuel<=(3*n+8192)/2+1 /\
stackSem.evaluate(stackLang.Call None (inl 0) None,stackSem.set_clock fuel (named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v)).
2:{ destruct goal as (fuel & wr & v & B & E1 & O & _);exists fuel;split;[exact B|exists wr,v;exact (conj E1 O)]. }
apply (renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs [] w
(named_start input ms) out events n).
- apply named_discharge.
- apply removed_memory_setup,R.
- reflexivity.
- reflexivity.
- reflexivity.
- discriminate.
- discriminate.
- discriminate.
- rewrite boost_eq. change (state_rel.state_rel ac CompilerConfig.regs 0 0 (wordSem.set_code book w)
(stackSem.set_code (fromAList QaYK.ds) (compiled_stack_start input ms)) [] 0).
rewrite (restored_start input ms R). exact (Qc6c.relation input ms R).
- exact (eq_ind_r (fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location) safe restored).
- rewrite restored. exact cost.
Qed.

Definition word_quote n:=23077+(118*((3*n+8192)/2+1)+58).
Theorem metered_word_certificate n:word_inputs n ->
Certificate(with_budget baselineSubmission(word_quote n))(finite(word_quote n)).
Proof. intro H;exact(weighted_run_certificate _ (word_renamed_runs _ H)). Qed.
End QcID.

Module QcIE.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G QaEb QKb QvQ QaLJ QdG QaA4 QgF QaTp.
Import Qb3 QGQ QJU QJ QalP QJw QwY Qvi Qfn Qlx QBv QrX Qsa Qwv QFC QDl.
Import Qa9x Q4p QacI QbZh Qa9y QrL Qbt2 Q7v Q0Y QyE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbTq QW0 QG QaV QaGN Qa9F QbJj QbN0 QcrX.
 
Import QbZS QvP Qb3 Qb1 Qc4 Qwv QaA.

Definition silent (_:exp 64)(_:prog 64):option N:=None.
Lemma silent_checks {F} root(start:state 64 F):forall p,reached_loops root start silent p.
Proof.
fix IH 1;intro p;destruct p;cbn [reached_loops];try exact I;try solve[split;apply IH|apply IH|intros n H;discriminate].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.
Definition from_beacon (n:N)(p:prog 64):option N:=
if before_call "process_unchecked_system_transaction" p then Some n else None.
Example one_cut n:marked_regions(from_beacon n) block_body=[(beacon_call_site,n)].
Proof. reflexivity. Qed.
Definition pre_quote n:=region_quote (from_beacon n) silent block_known block_body.


Theorem priced_head(start:state 64 HostMemory.HostMemory) n k:
reached_budget QG.entry_call start beacon_call_site n ->
region_quote (from_beacon n) silent block_known block_body=Some k -> reached_budget QG.entry_call start block_body k.
Proof.
intros R Q;refine(region_quote_sound (from_beacon n) silent block_known (reached QG.entry_call start)(fun _=>true) _ _ block_body k _ _ Q).
- intros p s q u _ _ T Step;exact(reached_child _ _ _ _ _ _ T Step).
- intros f ps p sh z D H;apply(everywhere_reached QG.entry_call start);exact(block_known_sound _ _ _ _ _ _ D H).
- apply listed_regions_sound;rewrite one_cut;intros q m [E|[]];injection E as <- <-;exact R.
- apply loops_checks,silent_checks.
Qed.
Theorem priced_part(start:state 64 HostMemory.HostMemory)cost:let root:=QG.entry_call in
mapped start ->reached_budget root start block_bloom_call bloom_call_price ->
block_callees root start cost ->forall p n,
region_quote bloom_marks silent (known_env cost) p=Some n -> reached_budget root start p n.
Proof.
intros root M Bloom Calls p0 n0 Quote.
refine(region_quote_sound bloom_marks silent (known_env cost)(reached root start)(fun _=>true) _ _ p0 n0 _ _ Quote).
- intros p s q u _ _ R Step;exact(reached_child _ _ _ _ _ _ R Step).
- intros f ps p sh n D;unfold known_env;destruct(existsb(fun k=>bool_decide(f=k))block_calls)eqn:H.
+ intros [= <-];apply existsb_exists in H as(k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply(everywhere_reached root start);exact(block_known_sound _ _ _ _ _ _ D Q).
- apply marked_regions_hold;intros q n Q s r t k At Ms E Ok W;unfold bloom_marks in Q;destruct(block_bloom_mark q)eqn:Mk;[injection Q as <-|discriminate Q].
pose proof(reached_selected block_bloom_mark _ _ _ _(proj1 M)At Mk)as In;change(List.In q(guest_sites block_bloom_mark QG.entry_call))in In;rewrite block_bloom_sites in In;destruct In as[<-|[]].
exact(Bloom s r t k At Ms E Ok W).
- apply loops_checks,silent_checks.
Qed.
End QcIE.

Module Qc6d.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G QaEb QKb QvQ QaLJ QdG QaA4 QgF QaTp.
Import Qb3 QGQ QJU QJ QalP QJw QwY Qvi Qfn Qlx QBv QrX Qsa Qwv QFC QDl.
Import Qa9x Q4p QacI QbZh Qa9y QrL Qbt2 Q7v Q0Y QyE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
Import Qak QbTq QW0 QG QaV QaGN Qa9F QbJj QbN0 QcrX.
 
Import QbZS QvP Qb3 Qb1 Qc4 Qwv QcIE QbeJ.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=function_body guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent (known_env c).
Definition item c a d (p:prog 64):=match p with
| panLang.Call (Some(None,None)) f _=>if bool_decide(f=system_name) then Some(statement_steps p+(a+0)) else if bool_decide(f=request_name) then Some(statement_steps p+(d+0)) else ordinary c p
| _=>ordinary c p end.
Fixpoint pool (c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
| O,_=>ordinary c p
| Datatypes.S j,Seq (While _ _) q=>prefix_grade 1(sum_grades (Some b)(pool c a b d j q))
| Datatypes.S j,Seq l q=>prefix_grade 1(sum_grades (item c a d l)(pool c a b d j q))
| Datatypes.S j,Dec _ _ _ q=>prefix_grade(statement_steps p)(pool c a b d j q)
| _,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables (c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:reached_budget QG.entry_call start block_bloom_call bloom_call_price.
Hypothesis Calls:block_callees QG.entry_call start c.
Hypothesis Sys:returns_paid C QG.entry_call start system_program a.
Hypothesis Req:returns_paid C QG.entry_call start request_program d.
Hypothesis Tx:returns_paid C QG.entry_call start tx_loop b.
Definition enough p v:=forall n,v=Some n ->returns_paid C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p (ordinary c p).
Proof.
intros Fl n Q;apply paid_flat;[exact Fl|exact(priced_part start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p (item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as [[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n [= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP guest_table request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n [= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP guest_table system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _ <- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Lemma seq_ok l q x y:enough l x ->enough q y ->enough(Seq l q)(prefix_grade 1(sum_grades x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros [= <-];exact(paid_seq C QG.entry_call start l q i j (L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->enough q(pool c a b d j q)->enough (Seq l q)(pool c a b d (Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _ (item_ok _ F) Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:enough q(pool c a b d j q)->enough (Dec k sh e q)(pool c a b d (Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros [= <-];exact(paid_dec C QG.entry_call start k sh e q x (Q x eq_refl)).
Qed.
Lemma pool_end p:floor_ok p=true ->enough p(pool c a b d O p).
Proof. intro F;destruct p;exact(ordinary_ok _ F). Qed.
Lemma pool_loop q j:enough q(pool c a b d j q) ->enough (Seq tx_loop q)(pool c a b d (Datatypes.S j) (Seq tx_loop q)).
Proof. intro Q;refine(seq_ok tx_loop q (Some b) _ _ Q);intros n [= <-];exact Tx. Qed.
Local Opaque pool enough.
Theorem pool_ok:enough beacon_call_site (pool c a b d 15%nat beacon_call_site).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_end;vm_compute;reflexivity.
Qed.
End Block.
End Qc6d.

Module Qc6e.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QbT1 QN1 Qlx QaYO Qxl QJw Q9r Qb3 QGQ QHX.
Import QBv QrX Qsa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import Qwv.
Definition combined (p:prices) block:=p Attempt+p Init+p Header+block.
Definition joint_work (p:prices) block:=N.max (p Oversized) (entry_total p (combined p block)).
Definition joined_block (p:prices) n:=covered_starts(fun _ _ s0 k=>
block_callees QG.entry_call (set_clock k s0)(block_cost p) ->
reached_budget QG.entry_call (set_clock k s0) block_body n).
Theorem joint_cover p n:phases_ok p ->joined_block p n ->covered_work (joint_work p n).
Proof.
intros H BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808 (guest_input_length input)) as[Big|Fits].
{ apply(work_budget_mono input out (p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
apply(work_budget_mono input out (entry_total p (combined p n)));[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped (set_clock k s0)) by (split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Try:reached_budget QG.entry_call (set_clock k s0) (function_body guestFn_run_attempt) (combined p n)).
{ destruct(request_admitted input) eqn:Allowed.
2:{ intros u r v w Path;pose proof(installed_attempt_admitted input ctxt s0 k u D Path);congruence. }
unfold request_admitted in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000) by(change(le64 input(payload_start input+412)<=200000000) in Gas;rewrite P in Gas;exact Gas).
assert(Use:forall Q,covered_starts Q ->Q input ctxt s0 k) by(intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome)).
apply(Use _ (H Attempt));[exact(Use _ (H Init))|exact(Use _ (H Header))|].
apply(Use _ BlockReady).
- exact(block_costs_ok (set_clock k s0) p (Use _ (H PayloadTrie)) (Use _ (H SystemCall)) (Use _ (H Withdrawals)) (Use _ (H Requests))
(Use _ (H AccessList)) (Use _ (H AccessCheck)) (Use _ (H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _
(H Merkle input Gas out events E O ctxt s0 k res t C D Run Outcome) (wrapper_chain_work _ _ _ Try)) as Whole.
exact(entry_from_main (set_clock k s0) _ Map Whole res t j Run ltac:(intros ->;exact Outcome) Work).
Qed.
End Qc6e.

Module QdKV.
Import QaJe.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.

Import QaRE QbkW QaND Qayl Qauu QaEJ.


Import QatE QaYz QaoN Qbll Qau.


Import QbeI QgB.
Import QbZg QcG Qhv QaM Qd0 QcR QaF QaO.
Local Abbreviation row:=QarH.bloom_log_row.
Local Abbreviation rows:=QarH.bloom_rows.

Import QcfJ Q4G Qf4 QFB QL3 Q3G QaEb QbAP QuS.
Definition clear_bloom:=dynamic_clear(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match function_body guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@fine_budget F statement_steps clear_bloom 1000000.
Proof.
refine(goes_budget F sharp_log_table 4 _ [] _ (sharp_log_table_ok F) _).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,dynamic_clear,loc;open_step;gwalk;try solve[settle|few_bytes].
all:known_prices;unfold after in *;lia.
Qed.
Lemma bloom_return F:@fine_budget F statement_steps (panLang.Return(Const(n2w 0))) 2.
Proof.
refine(goes_budget F [] 2 _ [] _ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qayl.
Lemma count_by_budget {F}(s:state 64 F) logs:
64*log_count_at s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,log_budget.
generalize (log_data_at s logs) as d;intro d.
generalize (log_count_at s logs) as n;intro n.
rewrite <-(N2Nat.id n) at 1.
induction (N.to_nat n) as [|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn [row_prefix];unfold row_size_at;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front out) ->
receipt_budget s logs<=w2n heap_limit ->
Qf4.work_at s (function_body guestFn_logs_bloom) 56000000000000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=56000000000000000000-2000000).
assert(Q:Qf4.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply seq_work_after;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Lu:has_word u(strlit "logs")logs)by(unfold has_word;rewrite L;exact Logs).
assert(Preserve:forall a,receipt_source front out a ->memory u a=memory s a).
{ intros a (_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(log_layout_frame s u _ _ Data Preserve)as(Layout & Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n heap_limit)with 2952790016 in Budget.
apply declaration_work_sound;intros n Nv p Pv i [= <-].
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
change(p=ValWord(log_data_at u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(log_data_at u logs))d)).
assert(Init:row_inv head hp out st pad front logs (log_count_at u logs)(log_count_at u logs)).
{ assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Su:keccak_scratch_layout u st pad front)by(unfold keccak_scratch_layout;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold log_count_at;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(seq_work_after rows (panLang.Return(Const(n2w 0))) head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(statement_steps rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (Q r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdKV.

Module QcIF.
Import QaJe.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.

Import QaRE QbkW QaND Qayl Qauu QaEJ.


Import QatE QaYz QaoN Qbll Qau.


Import Qa9 QJ Qat QaPK QaRE.

Import QbNP QdKV QbeI Qf4.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qf4.work_at (set_locals ls(dec_clock en)) p 56000000000000000000.
Import Qayl.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
w2n buf<=w2n hp ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
receipt_budget s logs<=w2n heap_limit ->
lreach (receipt_bloom_scope g yes no) s receipt_bloom_call en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(lexical_alloc s en (strlit "bloom")(Const(n2w 256)) _ 256 hp M H Fit ltac:(vm_compute;reflexivity) eq_refl R)
as(b & Mb & L & Mem & Hb & Room & Top & Body & G).
pose proof(bloom_lexical_site _ _ _ _ _ Body)as ->.
assert(Ob:has_word en(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:has_word en(strlit "logs")logs)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:keccak_scratch_layout en st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh (vs & Args & Look & _).
cbn [OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qf4.work_at ?e _ _=>set(entry:=e)end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
refine(priced_bloom entry _ hp st pad front logs (conj Mb(conj O(conj Hb(conj Layout(conj Top(conj (N.le_trans _ _ _ Fit Cap) Room)))))) B _ _).
all: destruct(log_layout_frame s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D & C & Bounds & Cells) & Same).
2: rewrite Same;exact Budget.
assert(Shift:forall a,receipt_source front buf a ->receipt_source front hp a).
{ intros a (Hi & Free);split;[exact Hi|unfold log_cell_free in *;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P & A & Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QcIF.

Module QdKW.
Import QaJe.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.
Import QaRE QaxR Qbjp.

Import QatE QbuZ Qauu Qayl QaEJ.
Import QbD7 QbNP QcIF Qa9.

Theorem lexical_fields {F}(s t:state 64 F) buf hp st pad front guard g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(QdR.lreach_seq _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Status & Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(QdR.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Bad|(v & Advance & Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(status_frame s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(QdR.lreach_seq _ _ _ _ _ Tail2)as[(Bad & _)|[Bad|(x & Word & Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(QdR.lreach_seq _ _ _ _ _ Tail3)as[(Bad & _)|[Bad|(y & Inc & Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
assert(Lv:has_word v(strlit "logs")logs)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:has_word y(strlit "logs")logs)by(unfold has_word;rewrite(framed_sound(strlit "logs")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,receipt_source front buf a ->memory y a=memory s a).
{ intros a (_&Free);unfold log_cell_free in Free;rewrite Area by lia;apply W;lia. }
destruct(log_layout_frame s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout (proj1 Room) Ly DataY ltac:(rewrite Eq;lia) Scope).
Qed.
End QdKW.

Module QdKX.
Import QaJe.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.
Import QaRE QaxR Qbjp.
Import QbuZ Qbp QnC.

Import QNW QbD7 Qauu Qayl QatE QaEJ.

Import QbNP QcIF QdKW Qa9 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F) hp st pad front logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
lreach (function_body guestFn_encode_receipt) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(QdR.lreach_deccall _ _ _ _ _ _ _ _ Run)as[(Bad & _)|(pc & ls & sh & val & mid & (vs & Args & Look & _) & Bound & _ & Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(logs_bound_return entry mid logs val Le (proj1(proj2(proj2 Re))) Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:has_word b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b receipt_alloc_size=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold receipt_alloc_size;cbn [eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(lexical_alloc b t (strlit "buf")receipt_alloc_size _ (receipt_budget s logs+400) hp Mb Hb Fit Small Sz Alloc)as(c & Mc & Lc & Mcb & Hc & Room & Top & Body & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(start & Read & Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad & _)|(p & Read & Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad & _)|(w & _ & Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair) head receipt_bloom_call t)in Fields.
assert(Lh:has_word head(strlit "logs")logs).
{ unfold head,d,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,receipt_source front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(log_layout_frame s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia) Layout A P Lh Rh ltac:(lia) Fields).
Qed.
End QdKX.

Module Qc6f.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qi3 Qbh Qao Qd9 QhT.
Import Qtr QcL Qc8 Qab.
Import QFl Qpe.
Import Qf9 Qbr Qbb QdU QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qnd Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgg QalA.
Import QzQ QNW QI2 Qie Qah QbU Qap QLX Qke QaG.

Import QwB QawF QbkX QatE Qauu.

Import Qba7 QcHi QdKX QcIF.
Theorem receipt_bloom_bound {F}(s en:state 64 F) out:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
receipt_log_inputs en ->
forall t,reached (function_body guestFn_encode_receipt)en (function_body guestFn_logs_bloom)t ->
Qf4.work_at t (function_body guestFn_logs_bloom) 56000000000000000000.
Proof.
intros M Floor (Physical & Layout) At Inputs t Path.
destruct(encoder_entry_heap s out M Floor en At)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(bloom_at_encoder en t (proj1 Me) Path)as(u & ls & rt & Lex & Ent & ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End Qc6f.

Module QdKY.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G QaEb QatZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.

Import QacH Q5g.
Definition finish_steps (vs:list (panSem.v 64)):N:=match vs with [panSem.Val (Word d);panSem.Val (Word p)]=>800+copy_steps(w2n (p-(d+n2w 9))%w)|_=>800 end.
Definition finish_out(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=
match vs,v with
|[panSem.Val(Word d);panSem.Val(Word p)],panSem.Val(Word x)=>
exists h:word 64, 1<=w2n h /\w2n h<=9 /\ x=(h+(p-(d+n2w 9)))%w
|_,_=>False end.
Theorem finish_list_spec F:@spec_ok F (strlit "rlp_finish_list") (priced finish_steps finish_out).
Proof.
eapply(body_ok F [(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)] 20);[tables;[exact(list_header_len_spec F)|exact(memcpy_spec F)|exact(encode_list_header_spec F)]|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr];destruct vs as [|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn [finish_steps] in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=copy_steps ?a|-_=>progress change a with (w2n (p-(d+n2w 9))%w) in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|cbn[finish_out];eexists;split;[|split;[|reflexivity]];unfold word_in in *;lia]].

Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) string_put);(strlit "rlp_finish_list",priced finish_steps finish_out)].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(encode_bytes_spec F)|exact(finish_list_spec F)]. Qed.

Lemma pushed_end(d p h:word 64):
((d+(h+(p-(d+n2w 9))))+n2w 9)%w=(p+h)%w.
Proof.
rewrite (WORD_ADD_COMM d), <-!WORD_ADD_ASSOC, WORD_SUB_ADD, WORD_ADD_COMM. reflexivity.
Qed.
Lemma finished_range(d p h:word 64):
9<=w2n(d+n2w 9)%w /\ w2n(d+n2w 9)%w<=w2n p -> w2n p<=domain_top+100 ->1<=w2n h ->w2n h<=9 ->
w2n(d+(h+(p-(d+n2w 9))))%w+9=w2n p+w2n h.
Proof.
intros A B C D.
destruct (sum_cases (d+(h+(p-(d+n2w 9))))%w (n2w 9)) as [E|E];
rewrite pushed_end, sum_value, (literal_value 9) in E by (unfold wrap,domain_top in *;lia).
- lia.
- destruct (sum_cases d (n2w 9))as [L|L];rewrite(literal_value 9)in L by(unfold wrap;lia).
+ unfold domain_top,wrap in *;pose proof(below_wrap(d+(h+(p-(d+n2w 9))))%w);unfold wrap in *;lia.
+ unfold domain_top,wrap in *;pose proof(below_wrap(d+(h+(p-(d+n2w 9))))%w);unfold wrap in *;lia.
Qed.
End QdKY.

Module QcIG.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G QaEb QatZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work absorb_price.

Import QacH Q5g.
Import QdKY.
Definition enc_price:N:=60000000000000.
Definition enc_state p n logs dst (a0:N) (l:env) (_:world) a:=exists i q,inside p (8*i) /\
l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000*i+200*N.min (w2n(q+n2w 9)%w) (domain_top+200).
Definition topics_state p n lg d i q log r nt a (l:env) (_:world) b:=exists j t w,
l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t);
(strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r);
(strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);
(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\
w2n t<=domain_top+100 /\w2n r+9<=w2n t /\b+100*w2n r<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn [vc turn panSem.ValWord ev evs word_of words_of op_word fresh name_eqb str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env function_body panLang.body
ZIP map List.map fst snd List.app rev List.rev call_vc spec_of priced returns cost_only pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy [pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with |- _ /\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:copy_steps n<=1000000000000.
Proof. unfold copy_steps,domain_size;lia. Qed.
Lemma short_string n:string_steps n<=1000000000000.
Proof. unfold string_steps,domain_size;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with |- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with |- 800+copy_steps ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=
unfold after,enc_price,domain_top in *;
repeat match goal with
| H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H (short_finish vs))as B;clear H
| H:?c<=string_steps ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H (short_string n))as B;clear H
end;
repeat match goal with
| H:?c<=1100000000000 |- _=>revert H
| H:?c<=1000000000000 |- _=>revert H
end;
clear - Cost Small Rest Pay; intros;lia.
Theorem enc_work F:@fine_budget F statement_steps (function_body guestFn_encode_logs) enc_price.
Proof.
refine(goes_budget F enc_table 6 _ [strlit "dst";strlit "logs"] _ (enc_table_ok F) _).
intros vs w L;destruct vs as [|d [|lg [|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k) by(intros ? ? k H _;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=enc_price) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as [[lg]|?|? ?];destruct d as [[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize (word_at w (lg+n2w 0)%w) (word_at w (lg+n2w 8)%w);intros p n.
apply(open_loop(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a (i & q & In & -> & Pay);reduce;pose proof(inside_size _ _ In) as Top;unfold domain_size in Top.
assert(Rest:a<=46000000000000)by(unfold domain_top in *;lia).
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in *;
try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H (short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,string_steps,domain_size in *;lia].
values.
match goal with |- goes ?T (Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(open_vc T m p l w a kx kb kn kr eq_refl _) end.
match goal with |- context [Seq (While _ _) ?q] => set (tail:=q) end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,string_steps,domain_size in *;lia].
change (w2n(n2w 20:word 64)) with 20 in *.
cbn [string_put] in H3.
destruct H3 as (L & _ & _ & Hi & Fit).
apply(open_loop(topics_state p n lg d i q (word_at u (p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w (word_at w' (word_at u (p+n2w i*n2w 8)%w+n2w 16)%w) a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,domain_top in *;lia.
- pose proof(literal_value 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value (q+n2w 9)%w w0 ltac:(unfold wrap,domain_top in *;lia)) as Early.
pose proof(sum_value (q+n2w 9+w0)%w (n2w 9) ltac:(unfold wrap,domain_top in *;lia)) as Later.
unfold after,string_steps in *;lia. }
intros l v b (j & t & old & -> & Small & Grow & Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,domain_top in *;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,domain_top,string_steps,domain_size in *;lia].
destruct v0 as [[x]|?|? ?];cbn [string_put] in H6;try solve[tauto].
destruct H6 as(_ & _ & Lo & _ & Safe).
change (w2n(n2w 32:word 64)) with 32 in *.
enc_reduce;split;[apply Hx;unfold after,domain_top,enc_price,string_steps in *;lia|].
exists (j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,domain_top in *;lia).
split;unfold after,string_steps in *;lia.
- unfold tail;enc_reduce.
repeat first [progress values|unknown|match goal with |- _ /\ _=>split| |- forall _,_=>intro end];
try exact I;
try solve[apply Hx;tail_pay Cost Small Rest Pay].
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
cbn[finish_out]in H5,H11;destruct H5 as(h & A & B & Eq);destruct H11 as(g & C & Dg & Eg).
cbn[string_put]in H9;destruct H9 as(_ & _ & Data & _ & Room).
clear - Pay Fit Cost Grow Small H3 H8 H10 A B Eq C Dg Eg Data Room.
unfold domain_top in *.
pose proof(literal_value 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value (q+n2w 9)%w w0 ltac:(unfold wrap;lia))as E0.
pose proof(sum_value (q+n2w 9+w0)%w (n2w 9) ltac:(unfold wrap;lia))as E1.
assert(E2:w2n(q+n2w 9+w0+w1)%w+9=w2n t+w2n h).
{ rewrite Eq;apply finished_range;unfold domain_top;lia. }
pose proof(sum_value (q+n2w 9+w0+w1)%w w2 ltac:(unfold wrap;lia))as E3.
rewrite Eg,pushed_end,(sum_value _ g) by(unfold wrap;lia).
cbn[finish_steps panSem.ValWord]in H3,H10.
unfold copy_steps in H3,H10.
rewrite sub_value in H3,H10 by lia.
unfold after,string_steps in *;lia.
Qed.
End QcIG.

Module Qb67.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEP QaO QaF Qf9 Qax Qdy Qce Qah9 QTW QV7 QbB QGq QSd QaZ Qbm Qah0 Q8T Qcj QcV Qb3 Qqn QtK QEK QmD QdW QkO QHZ QQj QG3 QMd QbJ QdH Qbx QZR Qcy QFU QSp QSP Qe8 Qcr QcF Qib Qcz Qv5 QqL Qkk QaS Qcv QuB QeT Qaq QT5 QmE QzO QoP Qh1 Qc7 QeC Qyr QTY Qsm QbZ Qso QlX Qp4 QcC QtA Qdh Qi6 Qrh QK1 Qkt Qa2 QaD QaX QWQ Qpc Qez Qjn Qtg QhZ QS6 QKx Qzi QaA Qub Q7i Que Qeu Qo1 Qkm Q7U Ql9 QsY Qby Q2T QGP QOx Qmm QoZ Qj5 Qln QnI Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qgo Qik Qsf Qrx QlV Qn1 Q7r QQT QO1 QbF QuE Qkv QCO QbI Q8S Qb1 Qfl QBu QAg Qxq QvG QpM QQz Q7K QJ8 Qnw QRj QNn QN0 QaAd Qa0w Q1p QaUx QaZb Qqs Qmx Qa0v QaHi Qat Qcc QaG QbP QaC QfZ QeZ Qdg QcD Qba QaI Qbs Qch Qjc Qf1 QbN Qgd QfE QbY Qeo QG2 QagG QaM QjK QiQ Qih QeW Qb7 Qbu Qbp Quk QeY QbC Qbo QbH Qao QhT QalA Qtr QFl Qpe QaGp QaW1 QLX QkF Qaqe QoC Qwx Qa0E QJW QaLY Qfu Qaj QI2 QawF QaPX QaNh Qajy Qarc QdK QpH QbS ProtectedGlobal QazC QwB Qbt QxM Qa1H QaGb Qo2 QVC Qyt QTk QjE Qh2 QjC QS4 QajX QaWu QaRh QkL QbK QbW Qdi Q2A QcA QkH QhR Q4k Qu2 Q33 Qb6 QY Qah QZN Qap QaU QcZ Qtp Qp6 QNi Qab QjV Qde QFE QFu Qam Qad QsX QcJ Qcb QYe QTO QeD Qcd Qbb Qbr Qke QkS QZU Qhe QhY QjM QdU Qau Q6c Q5W Qdn QmJ QhW QaJ QtX Qaz QaE Qa7 Qbv Qas Qdd QFJ Qar Qaw QaR QyN QgW Qae Qpr Q4o Qag Qiq QEZ Qac QVH Qbj Qbq Qbc QIs Q0f Q7s Qtb QHD QHd Q08 QG0 QHE Q6Y Qbk QZ QxY ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT0 Q5G Qym Qcg QaN Q7a Q4D QU Q79 Q5Y Qaaq Q8K QaaM Qaar Qabm Qaad Qab2 QacD Qaa7 Qadk Q3F Qaem Q9o Q3P QaaN Qae7 Q8r Q5f Q2U QbU QaY QalN QlR Qaen Qiz Qhu QVQ QaQ Qh5 Qpp QqW Qh6 Qjd QaqF QkB Qhr Qgz Qkz QZI QafC QasA Qaa8 QasB QaqJ.
Import QfS.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai QaL Qan QbX QaV Qay QaB QvT Qa5 Qbz Qi3 QcI QcU Qbh QcK Qcl QzQ Qba7 QaH QaP QdE QBV QL2 Q36.
Import Qaf Qc8 Qd9 Qab1 QcL QMQ.
Import Basic HostMemory.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR QOK QVY Qvt QFv QaCz.
Import Qa9A Qbbj.
Import Qc6f QcIG QcfK QaJJ QKD QT2 Q4p QdG QyE Q0Y Qao.
Import QbX Qay Qbr QaV Qan Qaa Qi3 Qa5 QvT Qbu Qa2w.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(function_body guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match counted_quote (full_over receipt_table) 2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:counted_quote (full_over receipt_table) 2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en (function_body guestFn_logs_bloom)t ->Qf4.work_at t (function_body guestFn_logs_bloom) 56000000000000000000) ->
reached_budget enc en enc receipt_price.
Proof.
intro Bloom;refine(reached_counted_quote enc en _ 2 (full_over_ok enc en receipt_table _) enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn [fst snd] in *.
- assert(E:p=function_body guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=function_body guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply everywhere_reached,enc_work.
Qed.
 
Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=outside_transaction_entry f&&negb(enc_name f).
Lemma encoder_checks:
(forallb(declaration_origin enc_header enc_name)(functions guestAst)=true /\forallb(excluded_entry(disallowed_parent enc_header (fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent enc_header (fun _=>false))(fun _=>true)QG.entry_call=true /\enc_header enc=true /\enc_header QG.entry_call=false) /\
(forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true /\before_cut out_mark enc_call calls_no_enc QG.entry_call=true) /\
guest_sites out_mark QG.entry_call=[message_continuation] /\
(forallb(excluded_entry enc_call later_calls)(functions guestAst)=true /\
forallb(fun p=>excludes_site enc_call later_calls p)(guest_sites tx_merge_marker QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller (start en:state 64 HostMemory.HostMemory):panSem.code start=guest_table ->reached QG.entry_call start enc en ->
exists caller,reached QG.entry_call start message_continuation caller /\reached receipt_prefix caller enc en.
Proof.
intros C At;destruct encoder_checks as((D & P & Top & Hit & Off) & (Closed & Init) & Only & Ex & Tail).
destruct(reached_incoming enc_header (fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)
as(site & v & Path & _ & [Bad|(f & args & ls & rt & N & Here & En & E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> & _);exact N).
assert(Bad:before_cut out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> & _).
- destruct kind as[[dst [[tag [key h]]|]]|];reflexivity.
- reflexivity. }
destruct(reached_cut _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q & u & Cut & Ru & Way).
pose proof(reached_selected _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(path_code _ _ C _ _ Ru)as Cu.
destruct(call_before_mark tx_merge_marker _ _ _ _ Way)as[(site1 & R1 & K1)|(m & t & Mm & R1 & R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(Qg9.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(reached_trans _ _ _ _ _ _ Ru R1)as Rm.
pose proof(reached_selected _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(excluded_reach enc_call later_calls Ex _ _ _ _ (path_code _ _ C _ _ Rm) Tail R2);congruence.
Qed.
Theorem covered_receipt:covered_budget enc receipt_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (receipt_callers_all covered_facts covered_histories)));intros input ctxt s0 k (Facts & Callers).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en (proj1 M) At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
refine(receipt_work en _ en r t j (reached_root _ _) Me E Ok W).
exact(receipt_bloom_bound caller en out (path_mapped _ _ _ _ M Rc) Floor Sponge Way (Inputs I en Way)).
Qed.


Print receipt_price.
End Qb67.

Module QdKZ.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.
Import QacH QaTq Q5g QaMZ.
Import Q4p QacI.
Import QbiE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcrC.
Definition loaded_auth (vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with [panSem.Val(Word p)]=>ordinaryDomain (p+n2w 40)%w|_=>False end.
Lemma auth_reads F:@spec_ok F (strlit "auth_payload_len") (returns loaded_auth).
Proof.
eapply(body_ok F [(strlit "tx_u256_encoded_len",cost_only 483);(strlit "rlp_word_encoded_len",cost_only 126)] 10).
- repeat (apply specs_cons;[eapply row_spec;[found|vm_compute;reflexivity]|]);apply specs_nil.
- found.
- reflexivity.
- intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_auth_payload_len;walk;try apply Hx.
match goal with |-match ?e with _=>_ end=>destruct e;[apply Hr;exact H1|exact I]end.
Qed.
End QdKZ.

Module QcIH.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.
Import QacH QaTq Q5g QaMZ.
Import Q4p QacI.
Import QbiE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcrC.
Import QdKZ.
Definition auth_specs:specs:=[(strlit "auth_payload_len",priced (fun _=>2000) (fun vs v=>True /\loaded_auth vs v));(strlit "rlp_list_header_len",cost_only 200)].
Lemma auth_specs_ok F:@specs_ok F auth_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold auth_specs.
apply specs_cons;[apply both_ok;[change(@spec_ok F (strlit "auth_payload_len")(cost_only 2000));refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|apply auth_reads]|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|apply specs_nil].
Qed.
Definition auth_len_price:N:=2000000000000.
Theorem auth_len_work F:@fine_budget F statement_steps (function_body guestFn_auth_list_payload_len) auth_len_price.
Proof.
refine(abstract_budget auth_specs 30 _ [strlit "recs";strlit "n"] _ (auth_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|b [|n [|? ?]]];try discriminate L;clear L.
unfold auth_len_price in Hx.
destruct b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_auth_list_payload_len,auth_specs;walk;try solve[apply Hx;nums].
1:apply(open_loop (fun l _ a=>exists i p,l=[(strlit "i",ValWord (n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 40)%w 120 i /\a<=100+5000*i)).
1:{ exists 0; eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & -> & Ch & Co);pose proof(chain_top (b+n2w 40)%w 120 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:True /\ loaded_auth _ _ |- _=>destruct D as(_ & D);cbn[loaded_auth]in D;exact(place_next _ 120 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QcIH.

Module QcII.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.
Import QacH QaTq Q5g QaMZ.
Import Q4p QacI.
Import QbiE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcrC.
Lemma word_assoc (a b c:word 64):(a+(b+c))%w=((a+b)+c)%w.
Proof. rewrite <-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition access_len_price:N:=2000000000000.
Theorem access_len_work F:@fine_budget F statement_steps (function_body guestFn_access_list_payload_len) access_len_price.
Proof.
refine(abstract_budget list_specs 30 _ [strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|b [|n [|? ?]]];try discriminate L;clear L.
unfold access_len_price in Hx.
destruct b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_access_list_payload_len,list_specs;walk;try solve[apply Hx;nums].
1:apply(open_loop (fun l _ a=>exists i p,l=[(strlit "i",ValWord (n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=100+1000*i)).
1:{ exists 0; eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & -> & Ch & Co);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
rewrite word_assoc in H;exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ H)). }
all:stuck Hx.
Qed.
End QcII.

Module Qcgv.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.
Import QacH QaTq Q5g QaMZ.
Import Q4p QacI.
Import QbiE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcIH QcII.
Definition list_specs:specs:=[(strlit "access_list_payload_len",cost_only 2000000000000);(strlit "auth_list_payload_len",cost_only 2000000000000);(strlit "auth_payload_len",cost_only 2000);
(strlit "tx_put_u256",cost_only 13100);(strlit "rlp_encode_word",cost_only 390);(strlit "rlp_list_header_len",cost_only 200);(strlit "rlp_encode_list_header",cost_only 390);
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) (fun vs v=>string_put vs v /\string_source vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D1 (access_len_work F))|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D2 (auth_len_work F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D4 (put_wide F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(string_spec F)|apply specs_nil].
Qed.
Definition grants_price:N:=18000000000000.
Theorem grants_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_authorizations) grants_price.
Proof.
refine(abstract_budget list_specs 30 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 32)%w 120 i /\a<=2000000010000+60000*i)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co);pose proof(chain_top (b+n2w 32)%w 120 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain (_+_+n2w 32)%w |- _=>exact(place_next _ 120 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
Definition access_price:N:=5300000000000000000000.
Theorem access_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) access_price.
Proof.
refine(abstract_budget list_specs 60 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=2000000010000+4000000000000*i)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with |- goes _ _ (While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_) _ ?t _ _ _ _=>
assert(Start:t<=a+3000) by nums;revert Start;generalize t;intros t0 Start;
apply(open_loop (fun l _ e=>exists j p q,l=[(strlit "j",ValWord (n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];
intros l u' e (j & p' & q' & -> & Ch' & Co');pose proof(chain_top keys 32 j eq_refl Ch') as Top';unfold domain_size in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_ /\string_source [_;_;panSem.Val(Word (n2w 32))] _ |- _=>destruct S as [_ S];unfold string_source in S;specialize(S ltac:(vm_compute;discriminate)) end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(place_next _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(inside_place _ _ S _) end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain (_+_+n2w 16)%w |- _=>exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
End Qcgv.

Module Qcgw.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 Q3Q Q3G Qjh QadD QJU QaiS QatG QaEb QaTp.
Import Q8a QaHI IRBackCapDecoderItems Qa1i Qa6t.
Import QacH QaTq Q5g QaMZ.
Import Q4p QacI.
Import QbiE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import QcIH QcII.
Definition list_specs:specs:=[(strlit "access_list_payload_len",cost_only 2000000000000);(strlit "auth_list_payload_len",cost_only 2000000000000);(strlit "auth_payload_len",cost_only 2000);
(strlit "tx_put_u256",cost_only 13100);(strlit "rlp_encode_word",cost_only 390);(strlit "rlp_list_header_len",cost_only 200);(strlit "rlp_encode_list_header",priced (fun _=>390) (fun vs v=>written 1 9 (dst_arg vs) v));
(strlit "rlp_encode_bytes",priced (fun vs=>match vs with [_;_;panSem.Val (Word n)]=>string_steps (w2n n)|_=>0 end) (fun vs v=>string_put vs v /\string_source vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct writer_decls as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D1 (access_len_work F))|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D2 (auth_len_work F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ D4 (put_wide F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[exact(encode_list_header_spec F)|].
apply specs_cons;[exact(string_spec F)|apply specs_nil].
Qed.

Ltac cursor_nums:=
repeat match goal with
| H:written _ _ _ _ |- _=>cbn[written dst_arg word_in]in H;destruct H as(? & ? & ?)
| H:string_put _ _ /\ _ |- _=>destruct H as(H & _);cbn[string_put]in H;destruct H as(? & ? & ? & ? & ?)
end;
unfold domain_top,wrap in *;
repeat rewrite sum_value in * by (unfold wrap;lia);
nums.
Definition access_price:N:=20000000000000.
Theorem access_work F:@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) access_price.
Proof.
refine(abstract_budget list_specs 60 _ [strlit "dst";strlit "recs";strlit "n"] _ (list_specs_ok F) _).
intros vs w kx L Hx;destruct vs as [|d [|b [|n [|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as [[d]|?|? ?],b as [[b]|?|? ?],n as [[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;cursor_nums].
1:match goal with |- goes _ _ (While _ _) _ _ ?a0 _ _ _ _=>
apply(open_loop (fun l _ a=>exists i p q,l=[(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain (b+n2w 16)%w 24 i /\a<=2000000010000+400*w2n p /\w2n p<=domain_top+100)) end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]. }
1:{ intros l u a (i & p & q & -> & Ch & Co & Pc);pose proof(chain_top (b+n2w 16)%w 24 i eq_refl Ch) as Top;unfold domain_size in Top.
reduce;split;[apply Hx;cursor_nums|split;intro G;walk].
all:try solve[apply Hx;cursor_nums].
match goal with |- goes _ _ (While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_) _ ?t _ _ _ _=>
assert(Start:t<=a+3000) by cursor_nums;revert Start;generalize t;intros t0 Start;
apply(open_loop (fun l _ e=>exists j p q,l=[(strlit "j",ValWord (n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord (n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=2000000009000+400*w2n p /\w2n p<=domain_top+100));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]|];
intros l u' e (j & p' & q' & -> & Ch' & Co' & Pc');pose proof(chain_top keys 32 j eq_refl Ch') as Top';unfold domain_size in Top' end.
reduce;split;[apply Hx;cursor_nums|split;intro G';walk].
all:try solve[apply Hx;cursor_nums].
- match goal with S:_ /\string_source [_;_;panSem.Val(Word (n2w 32))] _ |- _=>pose proof(proj2 S)as Source;unfold string_source in Source;specialize(Source ltac:(vm_compute;discriminate)) end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|split;cursor_nums]].
refine(place_next _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(inside_place _ _ S _) end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|split;cursor_nums]].
match goal with D:ordinaryDomain (_+_+n2w 16)%w |- _=>exact(place_next _ 24 i _ eq_refl eq_refl Ch (word_swap _ _ _) (cell_place _ D)) end. }
all:stuck Hx.
Qed.
End Qcgw.

Module QbTS.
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
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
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
Import QG Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import Qa8 QGE Qat QZ Qau Qaq QaB Qdj Qaj QaC QaI.
Import QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG Qgy Qpy.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaO QN2 QgT Qq1 QbO QE9 QmR QrG Qfs QaU QhS QbB QfG Qt4.
Import QcG QaF QN QT QU QQ.
Import Qbf QJ Q2d QIO QbV.
Import QuS QM4 Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ QarA QT2.
Import Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import Q0Y QgF QdG Q4p Qa9y QatG QbNO Qbbi QaMZ QbiE QaIl QbZe QrO QyE Qhm QaqK Q37 Qanc QvP QKD.
Import Qcgv Qcgw QaJJ QapR.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step (l:list(mlstring*N)) f:=match FLOOKUP guest_table f with None=>l|Some(_,(p,_))=>
match counted_quote (full_over l) 2 p with Some n=>(f,n)::l|None=>l end end.
Import QcIH QcII.
Definition signing_plan:=List.map strlit ["tx_encode_bound";"tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::(strlit "auth_list_payload_len",auth_len_price)::(strlit "access_list_payload_len",access_len_price)::message_list.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque guest_table full_prices counted_quote full_over.
Lemma signing_step_ok l f:List.Forall (given_on root start) l ->List.Forall (given_on root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|] eqn:D;[|exact G].
destruct(counted_quote _ 2 p)as[n|] eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn [fst snd] in *;rewrite D in D0;injection D0 as <- <- <-.
exact(reached_counted_quote root start _ 2 (full_over_ok _ _ l G) p n Q).
Qed.
Theorem signed_list_ok:List.Forall (given_on root start) message_list ->List.Forall (given_on root start) signed_list.
Proof.
intros G;rewrite <-signed_list_checked.
apply (fold_property signing_step (List.Forall (given_on root start)) signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|constructor;[|constructor;[|exact G]]]].
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (grants_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (auth_len_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(everywhere_reached root start _ _ (access_len_work F)).
Qed.
End Over.
Eval vm_compute in List.map snd (List.firstn 15 signed_list).
End QbTS.

Module QbqU.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import Qee QHa Qaq QbS QaO QaK QxJ QzN Qfd.
Local Opaque evaluate guest_table.

Import Qfs Qe6 Q0P.
Theorem caught_stop {F}(s t:state 64 F) b j h k:
mapped s -> evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
event_step s t (opcode_failed b j h) ->~cleanup_step s t k -> frame_stopped t.
Proof.
intros M Run Work Event Placed.
destruct Event as(pc & z & exn & Pc & Fetch & Grade & Fail & _).
destruct(frame_iteration_split s t k (proj1 M) Run Work)as[Clean|(pc' & u & byte & n & Pc' & Fetch' & Call & W & End & Cost)].
{ contradiction. }
rewrite Pc in Pc';injection Pc' as <-.
set(at_call:=frame_call_state(before_selection s)pc)in *.
rewrite Fetch in Fetch';injection Fetch' as B.
destruct(frame_call_execution at_call u _ n (proj1 M) Fetch Call W)as(y & price & G & [(rv & Ret & _)|(ex & m & Raised & Handler & _)]).
- rewrite Fail in Ret;discriminate.
- rewrite Fail in Raised;injection Raised as <- <-.
set(en:=dispatch_entry at_call(w2w b))in Fail.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Fail (M:mapped en)).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler)as(err & ls & fin & rv & -> & Slot & Body & Out).
change(frame_stopped(state_frame t));rewrite End,Out;exact(exception_marks_done _ _ _ Body).
Qed.
Definition cold {F}(s:state 64 F):Prop:=forall ev rec,active_child s ev -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=0.
Lemma stopped_cold {F}(s:state 64 F):frame_stopped s ->cold s.
Proof. intros St ev rec A R;exact(stopped_bit s ev rec R St). Qed.
End QbqU.

Module QbZW.
Import QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qazm QalJ.
Import QsQ Qlb Qvk QaoX Qa4Q QeM Qmg Qbge QaAo Qa1V QVk Q6S.
Import Q6w Qa5Q Qar6 QSZ QaUO Qik Qa4q Qa4p QaIK QaTP.
Import QaSU QaTO Qa1S QaTN QaFM QaDk QL1 QMJ Qazj QaxS Qaso Q7W.
Import QcC Q0L Q8Q QkH QVH QaRP QaCL QcA QbdP QaXX QaEs.
Import QBi Qvo QAe Qsc QaJv Qax1 QaTd QaYj QaPg QaTc Qavj QaG2.
Import Qbcq QafA Qaq0 Qbcr QbmT QbfF Qbp6 QPb Qah2 Qavn.
Import QaAz Qbw7 QasP QN2 Qase QaAB Qand QbTm QbTn QuQ QFr.
Import Qs5 Qj8 Qlk Qng QBk QyT Qm1 Qmh QD6 Qli Qhx QtE QqZ Qrz Qvi.
Import QvQ QrL QrO Qmy QgO QIf QED QNX Q3e QMN.
Import QjL QqX Qyn QLb QNF QtP QsD Qnz Q3V QIP.
Import QZm Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug.
Import QRE QPC Q5x QZy QEv.
Import Qqj Qq2 QuC Qkf Qhf Qo3 Qrr.
Import QrD Qr2 Qcc QuK Qcv Qem QlU Qti Qu7 Qvv QvI.
Import Qft Qg8 Qjo Qqe Qu8 Qtn Qt1 Qw6.
Import Qwd Qvr Qqw Qkq QqE Qvl Qv6 Qc6 Qi7.
Import Qv1 Qef Qyo Qt3 Qy5 Qzy QfC QmQ.
Import Qzq QrT Qzr Qur Qqr Qxn.
Import Qre Qxd QwA QEC QJl QGY QXc.
Import QJ3 QT6 QUe QNG.
Import QvL QWz Quz QE6.
Import QYx Q2I Q62 Q63 Q6y.
Import Q6T Q6U Q64 QxJ QpL Ql7 QDA QDv Qru QEr.
Import QjK QiQ QEj QEM QrH QyZ QGI QlY Qne.
Import Qxm QKI QwC QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY QEJ QtO QWx QJw QHX QrV Qr3 QHY.
Import QuY QAX QXD QRY QSn QzD Qpc QYH.
Import Qyj QZw Q0h QJA QPy QgF QZC Q0I QOz QIO QpO.
Import QrM QdG QfG Qtz QeQ Qoc QKR Qf4 Qxo QIj QtU Qx8 Q0i.
Import QRW QeS Qpk Q8C QOR Q8v Qh8 Ql4 QsG QOd.
Import QcM Q1A QeU QkU QdS QbV Qhn QjG Qiv Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QeR QdQ QkV Ql5 Qmv Qgt Qig Qd0.
Import Qci QjD Qjh Qer QlZ QlT Qld Qk5 Qmj Qmi.
Import QmW Qml Qmr QlO Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QhL Qe9 QnX.
Import Qiy QlS Qtt QlA Qih QnS Qsd Qsr QiJ QgY.
Import Qs0 Qsl QtG Quh QuP QgS Qbn Qda Qn7 QlF QaM QkI.
Import Qhz QoE Qfn QhX Qvx QxS MessageFields QgP QF2 Qi4 Qzo QqD QOL.
Import QFL QGe QJL Qd3 QOl QGE QhC QPR QPX QEI.
Import Qgy QgT QjU Q8P QSe QiC QHa Qcs QLm QmT.
Import QbQ Qba QAS QXL QB7 QLn QLv QMh.
Import QhK QuN QBz Q2C QCx Q9b QMV QNj.
Import QGy QAc QC7 Qvz Qd6 Qwy QNC Q3z Q30 QR3 QUJ Qnu QHC QWI.
Import Q5X QZL Qy8 Q0q QakY Qsg QaC3 QaEM QHV QaEa QaD8 QaEN.
Import QaEO QaC4 QKG Q4l QKb QIy.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import QjR QoT QKC QMc Qm5 QVU QgB QaC0 QaC1 QaAy QaBu QaC2 QaCy.
Import QazI Q0t Q2R Qauv QEE QPA Q9V QaBv QaAA QaxX QbvP.
Import QbL1 Qbp7 QbIi QaaR Qbpv QaZA Qano Qrg QpV Qgz Q2t.
Import Qum QrU QPP QbDG QbMR Qbpu QWg Qbzp Qdv Q5Z QaXJ.
Import QFg QmY Qp7 QmM QacC QauU QlR QI3 Qay9 QaZK QKx.
Import QbIj QbDH Qun QUa QVM Qbpx Qbpz QbC3 Qav1 Qbkd QaAV QfE.
Import QbMS QWt Qaru QaQZ QbWM QDk Qjn Qbbv QZz QPT QVG Qbeq Qb48.
Import QbR2 Qlm QXH QMA Q12 Qps QhQ Qqm Qbz1 QaoZ.
Import QzV QaQ9 QaAW Q67 Qbgi QnY QH4 QlL QAK QA7.
Import QrA QNv Qwi QvH QPV Qm0 Qpy QOE Q42 QJf.
Import Q0a Q6D Qsi Qzg QNL QRv QV3 Q1L QiG QVo Qy2 QGJ QYl.
Import QRR.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QpB Qcj Qmd Qja Q6n QhW Qg6 Qbx QB1 Qb0.
Import QVl Qk6.
Import lemmas.
Import asm.
Import alignment.
Import QzU Q0T QOw QWh QMy Q1O QOm QWu QS7 QVW QWr QWV.
Import QUD QSh QV5 QV4 QWU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QGN QFS QmG Qt8 Qyx QIW Qv9 QOV QHc QJe QRd.
Import QsK QtH QJX QjJ QSg QBX QOS Qdn Qde QE3.
Import QiS QVN QFI BBCopy Qt9.
Import SourceSemantics.
Import QtN QFd BBPc Q6G QKp QMB Q0b QwH Qzh QKf QqT Qol.
Import QHQ Qs8 QSk QM3 QWs Q68 QajO QGi QBL Qaz3 QXh Qac1.
Import QbmV QbQ9 QbmW QS6 Q2q QaW4 QaMb QauG QbU QOW Qb49.
Import Qb5a Qa9h QaKL QaUE QaTT QbQ8 QaDW QaP4 Qaom QtD.
Import QbXD QbQ7 Qa4B QXt Qbil QaFU QavH QIK QxD QeK Qup QbR4.
Import Qbwb QaMF Qaf9 QbQ1 QaqW QQI Qtl QbP Q1M QawS QaW3.
Import Qa88 Qbwc QPq Qbqa Qa3e QbQ2 Qbh4 QbQ3 QaLx QaEA.
Import Qaeh QavG QaKT Qalc Qvm QcZ QaL6 QbL4 Qqc Qa4E QaBi.
Import Qhb QKO QPk QbXC QqI Q9X QbQ4 QWi Qaz1 Qadi.
Import Qbzq QaCP QbQ5 Qaz2 QbdU Q66 QbQ6 QbaM.
Import QaWM Qarx Qrq QfL Qas Qdd QjH Qahp QbkK QbkL.
Import Qbp9 Qbny Qbqb Qbqc Qbqd QbR3 Qbww Qbp8.
Import QcY Qdm QrS QjF Qku QOq Qjp Q2F QEz Qss QkG.
Import QE1 Qbb3 Qxx QTp Qxv QyC Qv4 Q2p QuL QiW QYb.
Import Qagh Qav8 QbnR QnJ QXu QeI Qsx QaKF QbjP QD0 Qbb6.
Import QCQ QrB QQo QaPV Qbaq QbfE QgR QkY QrG QRZ Qb5.
Import QhE QaG QhP QiH Qcm Qbk QbH QeP Qfd Qiw QiD.
Import Qej Qf2 QhH Qe5 Qee Qjf QbC QDW QD1 QDn.
Import QE7 Qm9 QcX QET Qrm QahB QrQ Q0N QhN Qno QaiN.
Import QJx Qa0 QmZ Qty Qaia QahG Qel Qais QB6 Quq.
Import QsI Qr0 QbS QfH QwF QCV Qfs QHN Qv7 Qj4.
Import Qjy QEw QFz Qqi Qdy QeE QCW QJC QIA QxP.
Import QFF Qm2 QEx QX8 QmR QahH Qt4 QE9 QGa Q3W Qwm.
Import Qg0 Qbo Qahl QQv Qim Qjw QhS Qac9 QsZ Qdj QLT.
Import QBY QLd QsH QaaS QPe QeB QafI Qafp QJi Q5z QHy QeY.
Import Qait Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql.
Import Qvw QajG QCm Qhm QUW Qlc QaT Qa6 Qi0 Qnl QnN.
Import Qdo Qnx Qfg QbD QaiL QV9 QYy Q2L QdT QaI QhG Qc0.
Import QKv Qakr Qagm QKV Qoq Qow QlN QoB QVn.
Import Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ Qabe.
Import Q5a Qeq Qc7 QoP Qco QaS QhT QbM.
Import QdL QaF QaO QbB Qca QbA Qlu QBb Qk4 Qea Qaq Qmk.
Import Qbf QiO QaB QDJ QbO QdV QDQ Qmt Qeg QgV QDo.
Import Qok Qrk QpI Qcu Qks QbX Qck Qb4 Qtw.
Import QcU QKj Qc2 QeX QHJ Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5 Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg QtJ Qfb.
Import Qdk Qob Q89.
Import QMf Qabf Qabx Qwu QabG QabH.
Import Qade Qacw QacU Qic QJp Qaby Qk1 Qadw QadN.
Import Qadx Qpz Qbt QVE QyS Q6R QgK Qakq Qabg Qya.
Import Qna Qbp Qj7 Qir Qhp QiR QdN Qii QbL.
Import QBT Qagl Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI.
Import Qjg QEH QPv QAb QsJ QEm QIJ Qq8 QHS Ql3 QGh QzT Qqb.
Import Qhl QiN Qij Qbd Qfp QeA QfV QfN Qaf Qdx.
Import Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK.
Import Qcl ProtectedGlobal Qbv QbY Qay Qbb Qfa QbN QeG Qa1 Qcz.
Import Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae QbR QcH QdF.
Import Qa3 Qbw Qdl QaJ QaD QcF Qcr Qdh QdP.
Import Qb9 QdA Qav QU Qat Qaj QdZ Qdc QcN QeJ QaV Qbr.
Import QdU Qbm Qex Qfi Qc9 Qfm Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh QfY QeW Qf0 QfK Qf5.
Import QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD.
Import Qgc Qge QaP Qf7 Qgf Qcg Qgn.
Import Qgl Qgm Qfr QaA Qgp Qgi Qc1 QfW QcT.
Import Qau Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import QbI Qek Qax Qah Qgs Qb3 QdW Qga Qfz.
Import QbF QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO Qb2 Qgr Qc4 QcV.
Import QdM QeH Qet Qa2 Qar Qcd Qd2 QdC Qe0.
Import QaE Qbj QaR Qcq QcO QaX Qbe QaH Qaw Qbi.
Import QfB Qaz Qa8 Qi9 Qni Qaip Qb8 QaQ QzB QWR.
Import Qa4M Qbh3 QaLm QhB QhV QpU QaKK Qa0K Qa0L QaRS.
Import Qa51 Qa52 Qa53 Qa17 Qahn Qa54 Qa18 QaX1 QaSX.
Import QaAR QaLq Qa55 Qa56 Qaz0 QSs QaE7 QaNr Qjm QxY.
Import QF6 QaVD Qke QcB QY QT QaW Qnp Qap QaU Qip QaK.
Import Qct Qcx Qa4 QqJ QaL QQ Qa7 QcW Qab Qai Qan QJ.
Import QaY Qac QbE QiZ Qaa QN Qam Qhr Qa9 QaYf Qts QawN.
Import Qpf QiE Qak QG QZ Qsv QkT Q6p Qpo QPs QPz QNT.
Import Qte QaC Qec Q0P Qa66 QIa Qro Q7D Qrp QbdO QvX Q6W.
Import QbnS QbmS Qaus QatV QakC QbIk Qap8 Qaq5 QaxK Qaq6 QaBt.
Import QaCw QaCx QaCZ QaCv QaEc QaEd QaF4 QarA Qal3.













Import QarA Qal3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaEd QbqU.
Definition call_round {F}(x y:state 64 F)n:=(stayed_round(dec_clock x)y /\exists m,gas_potential y m /\m+98<=n) \/
(exists m l,frames x l /\frames y (Datatypes.S l) /\gas_potential y m /\m+98<=n) \/(stayed_round(dec_clock x)y /\cold y).
Definition call_result {F}(s t:state 64 F)ev rec:Prop:=
observed_equal s t ev rec /\len_aligned t ev /\
((active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev+98<=spendable s ev) \/
exists child fresh kind msg,
active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
frame_record child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\frame_link t fresh ev rec kind msg /\len_aligned t child /\
spendable t ev+spendable t child+100<=spendable s ev).
Lemma call98_result {F}(s t:state 64 F)ev rec:frame_record ev ->w2n rec+104<=w2n ev ->98<=spendable s ev ->
launch_result(less98 s ev)t ev rec ->call_result s t ev rec.
Proof.
intros Fr Gap Pos(Obs & Len & Cases);pose proof(less98_spendable s ev Fr Pos)as Eq.
split;[exact(proj1(less98_observed s t ev rec Fr Gap)Obs)|split;[exact Len|]].
destruct Cases as[(A & B & C)|(child & fresh & kind & msg & A & B & C & D & E & G & H & I & J)].
- left;split;[exact A|split;[exact B|lia]].
- right;exists child,fresh,kind,msg.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H(conj I _))))))));lia.
Qed.
Theorem call_launch_level input ctxt s0 k (byte:word 8)(x y:S) credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w byte)) ->
banked_buffer_head start x ->guest_arenas x ->metered_head x ->reached QG.entry_call start frame_loop x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->gas_potential x credit ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
(forall u ev rec,reached QG.entry_call start frame_dispatch_call en ->evaluate(frame_dispatch_call,en)=(None,u) ->
clock y<=clock u ->mapped en ->executing_stack_state x ev rec ->aligned_stack en ev rec ->placed_frame_buffer en ev ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z rv,evaluate(dispatcher,dispatch_entry en(w2w byte))=(Some(panSem.Return rv),z) ->low_launch en ev rec z) /\
(forall z exn,evaluate(dispatcher,dispatch_entry en(w2w byte))=(Some(Exception(strlit "EvmErr")exn),z) ->stays_put en u ev rec)) ->
forall e,event_step(dec_clock x)y e ->needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
call_round x y credit.
Proof.
intros D start NR Pc en Fetch Bank Arena Meter Loop On Run Pot W NC Rule e Event _ _ _.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
destruct(proj1(reflected_potential_exact _ _) Pot)as(d & Input).
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:aligned_stack en ev rec).
{ refine(aligned_stack_data x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
assert(Em:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Loop ltac:(cbn;auto)).
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(buffer_data_transfer x en ev eq_refl Buf)Fr Gap)as(Success & Failure).
destruct(runnable_or_cleanup (dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
assert(Chain:current_chain(dec_clock x)ev rec tail)by exact(conj E(conj R(Qte.spill_chain_memory x(dec_clock x)ev rec _ eq_refl Spill))).
assert(Stay:stays_put en(state_frame y)ev rec ->spendable y ev+98<=spendable(dec_clock x)ev ->call_round x y credit).
{ intros(Obs & _ & Et & Rt & _)Debit;left;split.
2:{ assert(Bit:runnable_bit y ev rec<=1)by(unfold runnable_bit;destruct(_ && _)%bool;lia).
destruct(nested_amount(dec_clock x)y ev rec tail origin stack credit 98 Nest Chain Et Rt Obs
ltac:(change(spendable y ev+1+runnable_bit y ev rec+98<=spendable(dec_clock x)ev+1+runnable_bit(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia)
(potential_memory x (dec_clock x) credit eq_refl eq_refl Pot))as(m & Pm & Le);exists m;split;[exact Pm|lia]. }
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
exact(conj Et(conj Rt Obs)). }
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock x)y j q (proj1 Mx) Run W Event).
- pose proof Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez).
pose proof(fetched_byte_agrees(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct(Success z rv Body)as(Rich2 & Res);change(launch_result(less98 en ev)(state_frame z)ev rec)in Res;rewrite <-Ez in Res.
destruct(call98_result en(state_frame y)ev rec Fr Gap Rich2 Res)as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & msg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
+ apply Stay;[refine(conj Obs(conj Len(conj Et(conj Rt _))));change(spendable(state_frame y)ev<=spendable en ev);lia|exact Pay].
+ right;left;destruct Meter as(base & c & Mt & _).
assert(c=credit)as ->by(exact(potential_determined x c credit(proj1 Mt)Pot)).
destruct(proj2(open_launch_credit x y ev rec tail origin stack base credit child fresh kind msg Nest(conj E(conj R Spill)) Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Mt))as((m & Pm & Le) & n0 & Fx & Fy).
exists m,n0;exact(conj Fx(conj Fy(conj Pm Le))).
- right;right;split;[|exact(stopped_cold y(caught_stop (dec_clock x) y _ _ _ _ Mx Run W Event NC))].
pose proof Event as(p1 & z & exn & P1 & F1 & _ & Body & _).
pose proof(fetched_byte_agrees(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
pose proof(Failure z exn Body)as Put;change(stays_put en(state_frame u)ev rec)in Put.
assert(End':state_frame u=state_frame y)by(rewrite End;reflexivity);rewrite End' in Put.
destruct Put as(Obs & Al2 & Et & Rt & Sp).
intros e2 r2 Live2 _ _.
pose proof(proj1(proj1 Live2))as E2;pose proof(proj1(proj2(proj1 Live2)))as R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e2))in E2;change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r2))in R2.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in E;rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
exact(conj Et(conj Rt Obs)).
Qed.
Definition range_call_on (start:S) lower (Kind:S->S->N->Prop):=
forall head x y,reached QG.entry_call start driver head ->
Qb4.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<clock y ->banked_buffer_head start x ->guest_arenas x ->metered_head x ->
forall credit,gas_potential x credit ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->Kind(dec_clock x)y j ->
forall e,event_step(dec_clock x)y e ->needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
call_round x y credit.
End QbZW.

Module Qb68.
Import QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qazm QalJ.
Import QsQ Qlb Qvk QaoX Qa4Q QeM Qmg Qbge QaAo Qa1V QVk Q6S.
Import Q6w Qa5Q Qar6 QSZ QaUO Qik Qa4q Qa4p QaIK QaTP.
Import QaSU QaTO Qa1S QaTN QaFM QaDk QL1 QMJ Qazj QaxS Qaso Q7W.
Import QcC Q0L Q8Q QkH QVH QaRP QaCL QcA QbdP QaXX QaEs.
Import QBi Qvo QAe Qsc QaJv Qax1 QaTd QaYj QaPg QaTc Qavj QaG2.
Import Qbcq QafA Qaq0 Qbcr QbmT QbfF Qbp6 QPb Qah2 Qavn.
Import QaAz Qbw7 QasP QN2 Qase QaAB Qand QbTm QbTn QuQ QFr.
Import Qs5 Qj8 Qlk Qng QBk QyT Qm1 Qmh QD6 Qli Qhx QtE QqZ Qrz Qvi.
Import QvQ QrL QrO Qmy QgO QIf QED QNX Q3e QMN.
Import QjL QqX Qyn QLb QNF QtP QsD Qnz Q3V QIP.
Import QZm Q5N QK6 Q5p QQa QLR Qwf QMU Q5w Qvg Qug.
Import QRE QPC Q5x QZy QEv.
Import Qqj Qq2 QuC Qkf Qhf Qo3 Qrr.
Import QrD Qr2 Qcc QuK Qcv Qem QlU Qti Qu7 Qvv QvI.
Import Qft Qg8 Qjo Qqe Qu8 Qtn Qt1 Qw6.
Import Qwd Qvr Qqw Qkq QqE Qvl Qv6 Qc6 Qi7.
Import Qv1 Qef Qyo Qt3 Qy5 Qzy QfC QmQ.
Import Qzq QrT Qzr Qur Qqr Qxn.
Import Qre Qxd QwA QEC QJl QGY QXc.
Import QJ3 QT6 QUe QNG.
Import QvL QWz Quz QE6.
Import QYx Q2I Q62 Q63 Q6y.
Import Q6T Q6U Q64 QxJ QpL Ql7 QDA QDv Qru QEr.
Import QjK QiQ QEj QEM QrH QyZ QGI QlY Qne.
Import Qxm QKI QwC QS9 Qxl QE5 QzH QKQ.
Import QGQ QwY QEJ QtO QWx QJw QHX QrV Qr3 QHY.
Import QuY QAX QXD QRY QSn QzD Qpc QYH.
Import Qyj QZw Q0h QJA QPy QgF QZC Q0I QOz QIO QpO.
Import QrM QdG QfG Qtz QeQ Qoc QKR Qf4 Qxo QIj QtU Qx8 Q0i.
Import QRW QeS Qpk Q8C QOR Q8v Qh8 Ql4 QsG QOd.
Import QcM Q1A QeU QkU QdS QbV Qhn QjG Qiv Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QeR QdQ QkV Ql5 Qmv Qgt Qig Qd0.
Import Qci QjD Qjh Qer QlZ QlT Qld Qk5 Qmj Qmi.
Import QmW Qml Qmr QlO Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QhL Qe9 QnX.
Import Qiy QlS Qtt QlA Qih QnS Qsd Qsr QiJ QgY.
Import Qs0 Qsl QtG Quh QuP QgS Qbn Qda Qn7 QlF QaM QkI.
Import Qhz QoE Qfn QhX Qvx QxS MessageFields QgP QF2 Qi4 Qzo QqD QOL.
Import QFL QGe QJL Qd3 QOl QGE QhC QPR QPX QEI.
Import Qgy QgT QjU Q8P QSe QiC QHa Qcs QLm QmT.
Import QbQ Qba QAS QXL QB7 QLn QLv QMh.
Import QhK QuN QBz Q2C QCx Q9b QMV QNj.
Import QGy QAc QC7 Qvz Qd6 Qwy QNC Q3z Q30 QR3 QUJ Qnu QHC QWI.
Import Q5X QZL Qy8 Q0q QakY Qsg QaC3 QaEM QHV QaEa QaD8 QaEN.
Import QaEO QaC4 QKG Q4l QKb QIy.
Import GasLimit.
Import pan_commonProps.
Import rich_list.
Import QjR QoT QKC QMc Qm5 QVU QgB QaC0 QaC1 QaAy QaBu QaC2 QaCy.
Import QazI Q0t Q2R Qauv QEE QPA Q9V QaBv QaAA QaxX QbvP.
Import QbL1 Qbp7 QbIi QaaR Qbpv QaZA Qano Qrg QpV Qgz Q2t.
Import Qum QrU QPP QbDG QbMR Qbpu QWg Qbzp Qdv Q5Z QaXJ.
Import QFg QmY Qp7 QmM QacC QauU QlR QI3 Qay9 QaZK QKx.
Import QbIj QbDH Qun QUa QVM Qbpx Qbpz QbC3 Qav1 Qbkd QaAV QfE.
Import QbMS QWt Qaru QaQZ QbWM QDk Qjn Qbbv QZz QPT QVG Qbeq Qb48.
Import QbR2 Qlm QXH QMA Q12 Qps QhQ Qqm Qbz1 QaoZ.
Import QzV QaQ9 QaAW Q67 Qbgi QnY QH4 QlL QAK QA7.
Import QrA QNv Qwi QvH QPV Qm0 Qpy QOE Q42 QJf.
Import Q0a Q6D Qsi Qzg QNL QRv QV3 Q1L QiG QVo Qy2 QGJ QYl.
Import QRR.
Import HostMemory.
Import extra.
Import option.
Import alist.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QpB Qcj Qmd Qja Q6n QhW Qg6 Qbx QB1 Qb0.
Import QVl Qk6.
Import lemmas.
Import asm.
Import alignment.
Import QzU Q0T QOw QWh QMy Q1O QOm QWu QS7 QVW QWr QWV.
Import QUD QSh QV5 QV4 QWU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QGN QFS QmG Qt8 Qyx QIW Qv9 QOV QHc QJe QRd.
Import QsK QtH QJX QjJ QSg QBX QOS Qdn Qde QE3.
Import QiS QVN QFI BBCopy Qt9.
Import SourceSemantics.
Import QtN QFd BBPc Q6G QKp QMB Q0b QwH Qzh QKf QqT Qol.
Import QHQ Qs8 QSk QM3 QWs Q68 QajO QGi QBL Qaz3 QXh Qac1.
Import QbmV QbQ9 QbmW QS6 Q2q QaW4 QaMb QauG QbU QOW Qb49.
Import Qb5a Qa9h QaKL QaUE QaTT QbQ8 QaDW QaP4 Qaom QtD.
Import QbXD QbQ7 Qa4B QXt Qbil QaFU QavH QIK QxD QeK Qup QbR4.
Import Qbwb QaMF Qaf9 QbQ1 QaqW QQI Qtl QbP Q1M QawS QaW3.
Import Qa88 Qbwc QPq Qbqa Qa3e QbQ2 Qbh4 QbQ3 QaLx QaEA.
Import Qaeh QavG QaKT Qalc Qvm QcZ QaL6 QbL4 Qqc Qa4E QaBi.
Import Qhb QKO QPk QbXC QqI Q9X QbQ4 QWi Qaz1 Qadi.
Import Qbzq QaCP QbQ5 Qaz2 QbdU Q66 QbQ6 QbaM.
Import QaWM Qarx Qrq QfL Qas Qdd QjH Qahp QbkK QbkL.
Import Qbp9 Qbny Qbqb Qbqc Qbqd QbR3 Qbww Qbp8.
Import QcY Qdm QrS QjF Qku QOq Qjp Q2F QEz Qss QkG.
Import QE1 Qbb3 Qxx QTp Qxv QyC Qv4 Q2p QuL QiW QYb.
Import Qagh Qav8 QbnR QnJ QXu QeI Qsx QaKF QbjP QD0 Qbb6.
Import QCQ QrB QQo QaPV Qbaq QbfE QgR QkY QrG QRZ Qb5.
Import QhE QaG QhP QiH Qcm Qbk QbH QeP Qfd Qiw QiD.
Import Qej Qf2 QhH Qe5 Qee Qjf QbC QDW QD1 QDn.
Import QE7 Qm9 QcX QET Qrm QahB QrQ Q0N QhN Qno QaiN.
Import QJx Qa0 QmZ Qty Qaia QahG Qel Qais QB6 Quq.
Import QsI Qr0 QbS QfH QwF QCV Qfs QHN Qv7 Qj4.
Import Qjy QEw QFz Qqi Qdy QeE QCW QJC QIA QxP.
Import QFF Qm2 QEx QX8 QmR QahH Qt4 QE9 QGa Q3W Qwm.
Import Qg0 Qbo Qahl QQv Qim Qjw QhS Qac9 QsZ Qdj QLT.
Import QBY QLd QsH QaaS QPe QeB QafI Qafp QJi Q5z QHy QeY.
Import Qait Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql.
Import Qvw QajG QCm Qhm QUW Qlc QaT Qa6 Qi0 Qnl QnN.
Import Qdo Qnx Qfg QbD QaiL QV9 QYy Q2L QdT QaI QhG Qc0.
Import QKv Qakr Qagm QKV Qoq Qow QlN QoB QVn.
Import Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ Qabe.
Import Q5a Qeq Qc7 QoP Qco QaS QhT QbM.
Import QdL QaF QaO QbB Qca QbA Qlu QBb Qk4 Qea Qaq Qmk.
Import Qbf QiO QaB QDJ QbO QdV QDQ Qmt Qeg QgV QDo.
Import Qok Qrk QpI Qcu Qks QbX Qck Qb4 Qtw.
Import QcU QKj Qc2 QeX QHJ Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5 Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg QtJ Qfb.
Import Qdk Qob Q89.
Import QMf Qabf Qabx Qwu QabG QabH.
Import Qade Qacw QacU Qic QJp Qaby Qk1 Qadw QadN.
Import Qadx Qpz Qbt QVE QyS Q6R QgK Qakq Qabg Qya.
Import Qna Qbp Qj7 Qir Qhp QiR QdN Qii QbL.
Import QBT Qagl Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI.
Import Qjg QEH QPv QAb QsJ QEm QIJ Qq8 QHS Ql3 QGh QzT Qqb.
Import Qhl QiN Qij Qbd Qfp QeA QfV QfN Qaf Qdx.
Import Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK.
Import Qcl ProtectedGlobal Qbv QbY Qay Qbb Qfa QbN QeG Qa1 Qcz.
Import Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae QbR QcH QdF.
Import Qa3 Qbw Qdl QaJ QaD QcF Qcr Qdh QdP.
Import Qb9 QdA Qav QU Qat Qaj QdZ Qdc QcN QeJ QaV Qbr.
Import QdU Qbm Qex Qfi Qc9 Qfm Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh QfY QeW Qf0 QfK Qf5.
Import QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD.
Import Qgc Qge QaP Qf7 Qgf Qcg Qgn.
Import Qgl Qgm Qfr QaA Qgp Qgi Qc1 QfW QcT.
Import Qau Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import QbI Qek Qax Qah Qgs Qb3 QdW Qga Qfz.
Import QbF QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO Qb2 Qgr Qc4 QcV.
Import QdM QeH Qet Qa2 Qar Qcd Qd2 QdC Qe0.
Import QaE Qbj QaR Qcq QcO QaX Qbe QaH Qaw Qbi.
Import QfB Qaz Qa8 Qi9 Qni Qaip Qb8 QaQ QzB QWR.
Import Qa4M Qbh3 QaLm QhB QhV QpU QaKK Qa0K Qa0L QaRS.
Import Qa51 Qa52 Qa53 Qa17 Qahn Qa54 Qa18 QaX1 QaSX.
Import QaAR QaLq Qa55 Qa56 Qaz0 QSs QaE7 QaNr Qjm QxY.
Import QF6 QaVD Qke QcB QY QT QaW Qnp Qap QaU Qip QaK.
Import Qct Qcx Qa4 QqJ QaL QQ Qa7 QcW Qab Qai Qan QJ.
Import QaY Qac QbE QiZ Qaa QN Qam Qhr Qa9 QaYf Qts QawN.
Import Qpf QiE Qak QG QZ Qsv QkT Q6p Qpo QPs QPz QNT.
Import Qte QaC Qec Q0P Qa66 QIa Qro Q7D Qrp QbdO QvX Q6W.
Import QbnS QbmS Qaus QatV QakC QbIk Qap8 Qaq5 QaxK Qaq6 QaBt.
Import QaCw QaCx QaCZ QaCv QaEc QaEd QaF4 QarA Qal3.













Import QarA Qal3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaEd QbqU QbZW.
Theorem range_quiet_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->extended_lookup_core [60;59] start lower ->
forall byte,(byte=244 \/byte=250) ->range_call_on start lower(range_writer byte).
Proof.
intros D start U P Warm Core byte Which head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC & pc & b & Byte & Pc & Fetch & NE & NS).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Loop.
assert(Writer:List.In byte packet_writers)by(unfold packet_writers;destruct Which as[->| ->];cbn[List.In];auto 24).
assert(Kind:w2n b=244 \/w2n b=250)by(rewrite Byte;exact Which).
refine(call_launch_level input ctxt s0 k b x y credit j pc D ltac:(destruct Kind as[->| ->];discriminate) Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Frame:state_frame en=state_frame x)by reflexivity.
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(proj2 Al)as Aligned.
pose proof Fetch as Fe.
pose proof(range_ready_fields input ctxt s0 k lower byte _ D Writer(quiet_lookup_ready start lower byte Core Which)
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as CoreA;cbv beta in CoreA.
assert(CoreE:live_lookup_core en).
{ exact(lookup_core_frame(frame_call_state(before_selection(dec_clock x))pc)en Frame CoreA). }
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs pl rows n bo arr tx log builder msg fence first head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(active_warm_frame bs pl rows n bo arr tx log builder msg fence first (dec_clock x) en Frame AW)
as(child & cur & aa & ak & _ & _ & _ & St & L).
pose proof(proj1 L)as T.
pose proof(handles_from_core _ _ _ _ _ _ _ _ _ _ _ _ _ T CoreE)as Ix.
assert(Ex:executing_stack_state en ev rec)by(change(executing_stack_state(state_frame en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(proj2 L)as((fl & Rows) & Child).
destruct(warm_links_from_rows en fl ev aa ak msg Rows Child)as(W1 & W2).
pose proof(initialized_handler_layout input ctxt s0 k en bs pl rows n bo arr tx log builder msg fence first D Caller Ix)as Layout.
assert(Ga:guest_arenas en)by(change(guest_arenas(state_frame en));now rewrite Frame).
unfold w2w in Fe.
assert(Kinds:List.In(w2n b)[240;241;242;244;245;250])by(destruct Kind as[->| ->];cbn[List.In];auto 10).
assert(Writes:forall h,reached frame_dispatch_call en(function_body(opcode_decl(w2n b)))h ->state_frame h=state_frame en ->
light_pricing_writes h(opcode_decl(w2n b))ev rec).
{ intros h Hit H;exact(quiet_pricing_writes input ctxt s0 k lower en u (w2n b) ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Caller Call ltac:(lia) Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H). }
split.
- refine(returned_dispatch(w2n b)en u _ Kinds Fe Men _ _ Call).
{ intros a z Same(Pos & Res);split;[exact Pos|change(launch_result(less98 en ev)(state_frame z)ev rec);rewrite Same;exact Res]. }
intros h z r Hit H Body.
exact(quiet_low_outcome input ctxt s0 k en lower en h (w2n b) z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia) Kind H Body Buf Ga Men Fr Gap Ex (Writes h Hit H) Aligned r eq_refl).
- refine(failed_dispatch(w2n b)en u ev rec Kinds Fe Men Fr Gap _ Call).
intros h z r Hit H Body.
exact(range_quiet_outcome input ctxt s0 k en lower en h (w2n b) z _ ev rec D Caller Hit U P
ltac:(rewrite Call;cbn[snd];lia) Kind H Body Buf Ga Men Fr Gap Ex (Writes h Hit H) Aligned eq_refl).
Qed.
Theorem range_call_level input ctxt s0 k lower byte:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
byte<>253 ->List.In byte packet_writers ->dispatch_ready byte(low_ready_at lower byte)start lower ->
range_call_on start lower(range_writer byte).
Proof.
intros D start NR Writer Ready head x y At Past On Run Next Time Bank Arena Meter credit Pot j W
(NC & pc & b & Byte & Pc & Fetch & NE & NS).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Loop.
refine(call_launch_level input ctxt s0 k b x y credit j pc D ltac:(rewrite Byte;exact NR) Pc Fetch Bank Arena Meter Loop On Run Pot W NC _).
intros u ev rec Caller Call TimeU Men Live Al Buf Fr Gap.
pose proof(range_ready_fields input ctxt s0 k lower byte _ D Writer Ready
head x y j pc b At Past On Run Next ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
rewrite <-Byte in Fields.
exact(Fields u Call ltac:(lia)Buf Arena(proj2 Al)).
Qed.
Theorem range_value_call input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->payment_light_sites start lower ->selected_transfer_targets start lower ->
forall byte,(byte=241 \/byte=242) ->range_call_on start lower(range_writer byte).
Proof.
intros D start U P Warm Sites Paid byte Which.
apply(range_call_level input ctxt s0 k lower byte D).
{ destruct Which as[->| ->];discriminate. }
{ unfold packet_writers;destruct Which as[->| ->];cbn[List.In];auto 24. }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap
u' Body' Low' Buf Arena Len.
assert(Same:u'=u)by(pose proof(eq_trans(eq_sym Body')Body)as Q;injection Q as Q;exact Q).
rewrite Same,<-E.
exact(range_value_low input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(rewrite E;exact Which) ev rec Ex Buf Fr Gap Arena Len).
Qed.
Theorem called_level input ctxt s0 k cut (x y:S) n pc (b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
drop_premises start cut ->reached QG.entry_call start frame_loop x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut+1<clock y ->
banked_buffer_head start x ->guest_arenas x ->metered_head x ->gas_potential x n ->
forall j,source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)) ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->call_round x y n.
Proof.
intros D start(Layout & U & P & Warm & Light & Paid & Made & Clean & Wide & Above & Flags)At On Run Next Time Bank Arena Meter Pot j W NC Which Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
assert(C:panSem.code(dec_clock x)=guest_table)by exact(proj1(path_mapped _ _ _ _ M At)).
destruct(reached_frame_prefix start x(proj1 M)At)as(head & Top & Past).
destruct(frame_iteration_event(dec_clock x)y j C Run W)as(e & Event & _ & _).
assert(In:List.In(w2n b)funded_residual_bytes)by(rewrite funded_residual_bytes_checked;cbn[List.In];destruct Which as[[->| ->]|[->| ->]];auto 40).
assert(N82:w2n b<>82)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(N83:w2n b<>83)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
assert(NR:w2n b<>253)by(destruct Which as[[->| ->]|[->| ->]];discriminate).
pose proof(event_kind(dec_clock x)y e b pc j C Run W NC Event Pc Fetch)as Kind.
destruct(residual_events b In N82 N83 e Kind)as(Need & Push & Imm).
destruct(classic(early_dispatch_exit(dec_clock x)b \/short_stack_at(dec_clock x)b))as[Short|Long].
- assert(Stay:stayed_round(dec_clock x)y)by(apply kept_stayed;exact(excluded_kept input ctxt s0 k b x y n j pc D In Short Pc Fetch Bank Arena Meter At On Run Pot W NC e Event Need Push Imm)).
right;right;split;[exact Stay|].
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
destruct e as[q|b0 q|b0 q h].
+ exfalso;apply NC;exact(cleanup_actual_cost (dec_clock x)y j q (proj1 Mx) Run W Event).
+ exfalso;pose proof Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez).
pose proof(fetched_byte_agrees(dec_clock x)p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
destruct Bank as(ev & rec & tail & origin & stack & Live & Nest & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exact(excluded_never (frame_call_state(before_selection(dec_clock x))pc) z ev rec b rv In Short Mx Fr(proj1 Live)Body).
+ exact(stopped_cold y(caught_stop (dec_clock x) y _ _ _ _ Mx Run W Event NC)).
- assert(Wr:range_writer (w2n b)(dec_clock x)y j).
{ split;[exact NC|exists pc,b;split;[reflexivity|split;[exact Pc|split;[exact Fetch|split;intro H;apply Long;[left;exact H|right;exact H]]]]]. }
destruct Which as[V|Q].
+ exact(range_value_call input ctxt s0 k(cut+1)D U P Warm Light Paid _ V head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
+ destruct Light as(_ & _ & _ & _ & _ & _ & Look).
exact(range_quiet_call input ctxt s0 k(cut+1)D U P Warm Look _ Q head x y Top Past On Run Next Time Bank Arena Meter n Pot j W Wr e Event Need Push Imm).
Qed.
End Qb68.

Module Qbxr.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qal4 QbqU QbZW Qb68 QRZ.
 
Definition call_bank {F}(s:state 64 F) q:=exists n l b,gas_potential s n /\frames s l /\
b<=32 /\(b=32 \/cold s) /\q=n+64*N.of_nat l+b.
Lemma full_bank {F}(s:state 64 F)n l:gas_potential s n ->frames s l ->call_bank s(n+64*N.of_nat l+32).
Proof. intros P L;exists n,l,32;exact(conj P(conj L(conj (N.le_refl _) (conj (or_introl eq_refl) eq_refl)))). Qed.
Lemma call_bank_data {F}(s t:state 64 F) q:memory t=memory s ->globals t=globals s ->call_bank s q ->call_bank t q.
Proof.
intros M G(n & l & b & P & L & B & C & Q).
exists n,l,b;refine(conj(potential_memory s t n G M P)(conj(frames_data s t l M G L)(conj B(conj _ Q)))).
destruct C as[->|C];[left;reflexivity|right].
intros ev rec A R;unfold active_child in A;rewrite G in A,R.
unfold runnable_bit,QbD.cell_nat,gas_cell;rewrite M;exact(C ev rec A R).
Qed.
End Qbxr.

Module QdK0.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import Qee QHa Qaq QbS QaO QaK QxJ QzN Qfd.
Local Opaque evaluate guest_table.

Import Qfs Qe6 Q0P.

Import QaC QaI Qt4 Qcj Qau QbqU.
Local Opaque evaluate guest_table.
Section Return.
Context {F:Type}.
Definition last_stop (p:prog 64):=forall(s t:state 64 F) rv ev,
evaluate(p,s)=(Some(panSem.Return rv),t) ->active_child t ev ->memory t(ev+n2w 104)%w=panSem.Word(n2w 0).
Lemma last_seq p q:no_return p=true ->last_stop q ->last_stop(Seq p q).
Proof.
intros N K s t v ev E A.
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(p,a)N _ _ H w eq_refl)E)as(u & _ & Run).
exact(K u t v ev Run A).
Qed.
Lemma last_dec x sh e q:last_stop q ->last_stop(Dec x sh e q).
Proof.
intros K s t v ev E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r z]eqn:T;injection E as -> <-;exact(K _ z v ev T A).
Qed.
Lemma last_deccall x sh f args q:last_stop q ->last_stop(DecCall x sh f args q).
Proof.
intros K s t v ev E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:T;injection E as -> <-;exact(K _ u v ev T A).
Qed.
Lemma last_store:last_stop(Seq(Store(gas_addr(strlit "ev")104)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Proof.
intros s t v ev E A;destruct(return_after_store _ _ _ _ _ _ E)as(u & Run & Ret).
apply return_zero_state in Ret;subst t;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in A.
rewrite(proj2(store_keeps_bindings _ _ _ _ Run))in A.
exact(proj1(proj2(stored_word s u _ (panLang.Const(n2w 0)) _ (n2w 0)(gas_address_eval s _ ev 104 A)eq_refl Run))).
Qed.
Lemma selfdestruct_stop:last_stop(function_body guestFn_op_selfdestruct).
Proof.
unfold function_body;cbn[guestFn_op_selfdestruct panLang.body].
repeat first[exact last_store|apply last_dec|apply last_deccall|apply last_seq;[reflexivity|]].
Qed.
End Return.
End QdK0.

Module Qcgx.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import Qee QHa Qaq QbS QaO QaK QxJ QzN Qfd.
Local Opaque evaluate guest_table.

Import Qfs Qe6 Q0P.

Import QaC QaI Qt4 Qcj Qau QbqU.
Local Opaque evaluate guest_table.

Import Qss QE1 QhS Qapi QdK0 Qal4 QaF4 Qal3.
Lemma selfdestruct_route: dispatch_route(n2w 255:word 64)dispatcher=Some(route_steps 255,Some(nullary_leaf(strlit "op_selfdestruct"))).
Proof. vm_compute;reflexivity. Qed.
Lemma selfdestruct_decl:FLOOKUP guest_table(strlit "op_selfdestruct")=Some(nil,(function_body guestFn_op_selfdestruct,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma stopped_round {F}(s t:state 64 F) j pc (b:word 8):
mapped s ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
w2n b=255 ->eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->cold t.
Proof.
intros M Run W NC Byte Pc Fetch.
destruct(frame_iteration_event s t j(proj1 M)Run W)as(e & Event & _ & _).
destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(cleanup_actual_cost s t j q(proj1 M) Run W Event).
- destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & End).
pose proof(fetched_byte_agrees s p1 pc b0 b P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
unfold w2w in Body;rewrite Byte in Body.
set(en:=dispatch_entry(frame_call_state(before_selection s)p1)(n2w 255))in Body.
destruct(dispatch_route_sound _ _ _ selfdestruct_route en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
destruct(nullary_leaf_returns _ _ en z rv(proj1 M)(nullary_lookup _ _ selfdestruct_decl)Body)as(v & last & E & Mem & G).
intros ev rec A R.
unfold active_child in A;rewrite(f_equal (@globals 64 F)End:globals t=globals z),G in A.
pose proof(selfdestruct_stop _ last v ev E A)as Halt.
unfold runnable_bit,QbD.cell_nat,gas_cell;rewrite(f_equal (@memory 64 F)End:memory t=memory z),Mem,Halt;destruct(_=?_);reflexivity.
- exact(stopped_cold t(caught_stop s t _ _ _ _ M Run W Event NC)).
Qed.
End Qcgx.

Module QbBa.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qal4 QbqU QbZW Qb68 QRZ.
Import Qbxr Qcgx.
End QbBa.

Module Qcr4.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qo0 QG QT Qax QS9 Qxl QE5 QzH QKQ.
Import string.
Import mlstring.
Import finite_map.
Import QGQ QwY Qb3 QEJ QtO QWx QJw QN QHX.
Import QrV Qr3 QHY QuY QAX QXD QRY QSn QzD.
Import Qpc QYH Qyj QZw Q0h QJA QPy Qao QgF QZC.
Import Q0I QOz QIO.
Import words.
Import QpO QrM QY QcG QaF QdG QJ QbB QfG Qtz QiW QeQ QMc QKR.
Import Qdm Q0i QeS QasP Qf4 Qxo QIj QtU Qoc QbD Qacp QbM.
Import QaS QaO QgT QN2 QQ Qbf QaDD.
Import QcfL QxF QvP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
 
Import QaRp.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->gas_potential s n ->P s p ->has_heap s ->
evaluate(frame_iteration,dec_clock s)=(None,u) ->driver_active u ->
source_work statement_steps frame_iteration (dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/p'+98<=p \/(p'+32<=p /\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:spill_transitions root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:returns_paid rate root start frame_iteration terminal.
Hypothesis Done:forall s t,reached root start frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration (dear*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n) by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,gas_potential s n ->P s p ->has_heap s ->reached root start frame_loop s ->mapped s ->
evaluate(frame_loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps frame_loop s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(potential_positive s n Pot) as Positive.
assert(Idle:forall x h,~driver_active x ->has_heap x ->evaluate(frame_loop,x)=(r,t) ->source_work statement_steps frame_loop x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(idle_loop x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate (Some Error) t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(driver_active s)) as [On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as (v & G & NZ).
unfold frame_loop in E,W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta [ValWord] in E,W.
destruct(bool_decide(v=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn [negb andb] in E,W.
destruct(clock s=?0) eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn [negb andb] in W;destruct(evaluate(frame_iteration,dec_clock s)) as [res u] eqn:B.
assert(nt:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps frame_iteration (dec_clock s)) as [j J].
assert(Inside:reached root start frame_iteration (dec_clock s)) by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear (dec_clock s) Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-source_work_unfold,J in W;change(statement_steps(While frame_guard frame_iteration)) with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n) by(rewrite <-(N.mul_1_r (4+cheap)) at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s) by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work statement_steps frame_loop u=Some h ->evaluate(frame_loop,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None) as -> by(destruct Way as [->| ->];[reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)]).
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(mapped_preserved _ _ _ _ B M) as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(driver_active u)) as [Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active) as (m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J) as (p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
apply(ledger_step n m (dear*(p')) (dear*(p)) j (rate*room s) (rate*room u) (owed rate r t) h terminal Less);[|exact Sum].
destruct Pay as[(Le & K)|[Le|(Le & K)]].
+ assert(dear*(p')<=dear*(p)) by(apply N.mul_le_mono_l;lia);lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done (dec_clock s) u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear*98+rate*room s)in Charged;lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(source_work_total statement_steps frame_loop u) as [h H].
destruct res as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve[apply same_some in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)];
change(While frame_guard frame_iteration) with frame_loop in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k) in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n p,gas_potential s n /\n<=cap /\P s p /\p<=tokens) ->
returns_paid rate root start (function_body guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap) by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens)) by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s (strlit "go") One (panLang.Const(n2w 1)) _ (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) _ eq_refl _).
refine(seq_at rate _ frame_loop _ _ 2 _ (fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) x) by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i (potential_memory s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp) Heap
(reached_child _ _ _ _ _ _ Rx (seq_left_run frame_loop _ x)) M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End Qcr4.

Module QcIJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qss QkG QE1 Q0P QD0 QgR Qbb3 Qxx QiE Qdo QTp QaU Qec Qfs Qbf QbM QbL Qaq Qc5 Qaj QbS QbB QQ QJi QCm QcW QbO QaO Qxv QyC QJ Qv4 Q2p QRZ QN QG QaF QbD QhV QuL Qax.
Import SourceSemantics.
Import QiW QPs QPz QNT Qdk Qfb QYb QIa Qagh Qav8 QbnR.
Import QnJ QXu Qa66 QeI Qsx.
Import QaKF QbjP QD0 Qbb6 QCQ QrB QQo QaPV Qbaq QbfE QgR QkY Qrp Qro QrG QRZ.
Import Qb5 QaW QbO Qc7 QhE QaG QhP QaS Qac.
Import QiH Qaw Qcm Qbk Qah QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qf2 Qao Qan Qbg Qa7 Qa4 QhH Qe5.
Import QdV Qir Qee QaU Qjf QaO QaF QbC Qag.
Import Qii QiR Qhp.

Import QDW QD1 QDn QE7 Qm9 QcX QET Qj7.

Import Qrm QahB.
Import QrQ Q0N QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 QcW Qjy QEw QFz.
Import Qqi Qij Qdy Qai QeE Qb4 QG Qav QbB Qak QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB Qagm QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagm Qpz QKV.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP QaK Qco QaS QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb.

Import Qk4 QaU Qea Qaq Qmk Qbf QiO QaB QDJ QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu.
Import Qks.
Import QbX Qck Qb4.
Import Qtw.
Import QcU QKj Qc2 QeX QHJ.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qob.


Import Q89.
Import QMf Qabf.
Import Qabx Qwu.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qct Qaby Qk1 QbE.
Import Qadw.
Import QadN Qadx Qpz Qa4 Qbt.
Import QVE QyS Q6R QgK Qakq.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import QBT Qagl Qro Q7D Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI Qjg.
Import QEH QPv QAb.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Ast HostMemory.
Import Qa4M Qbh3 QaLm QhB QvX QhV.
Import QpU QaKK Qa0K Qa0L QaRS Qa51 Qa52 Qa53 Qa17 Qahn Qa54 Qa18 QaX1 QaSX QaAR QaLq Qa55 Qa56 Qaz0 QSs QaE7 QaNr Qjm QxY QF6 QaVD Qke QcB QY QT QaW Qnp Qap QaU QZ Qip QaK Qct Qcx Qa4 QqJ QaL QQ Qa7 QcW Qab Qai Qan QJ QaY Qac QbE QiZ Qaa QN Qam Qhr Qa9.
Import QaYf Qts QawN Qpf QiE Qak QG.
Import panSem.
Import Qsv QkT.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import alignment.
Import SourceSemantics.
Import QpU Qaq Qpf QgV QcZ QzU Q0T QEz.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.

Import QWU.

Import QU.
Import Qas.
Import QG QN QaS QJ.
Import Qbf.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.

Import QFd.
Import Qss BBPc Q6G QKp QrG QMB Q0b QKf QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo.
Import QPs QPz QNT.
Import Qte QaC Qec Q0P Qa66 QIa Qro Q7D Qrp QbdO Q6W Qaq5 Qap8 Qaq6 QbnS.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo Qaq5.
Import Qec QPs QPz QNT.

Import Qbp QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qke Qazm QalJ QfH QsQ Qb5 Qalc Qlb Qvk QaoX Qa4Q QeM Qmg QbD Qbge.
Import QaAo Qa1V QJf QU QiN QZ QbC QVk Q6S Q6w Qa5Q Qbt QaN QgK.
Import QdT QbE Qya Qar6.
Import QE3 Qbb QSZ QaUO Qag Q0T.
Import Qvm QVl QEz.
Import Qik QfL Qav QaV Qcl QcK Qwu Qcd Qbr Qa4q Qdc Qa4p.
Import QRv QaIK QaTP QaSU Qij QaTO Qa1S QaTN QaFM QaDk Qah QL1 QMJ Qazj QaxS Qaso Qts Q7W Qeg Qaf QcC Q0L.
Import QaY Q8Q.
Import QkH QVH QaRP QaCL Qde Qac Qa9 Qan.
Import QcA Qam.
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS Qap QkY Qmd QaXX Qja Qa4 Qql QqJ QcZ QcW QbO QE9 QmR Qaa Qqc QhV Qt4 Qae.
Import QaEs QBi Qvo QAe Qsc QQo QaH Qbv Qaz QaE Qa7.
Import QmG QaoZ Qs8 BBCopy QgR QAK QA7 QaJv QiE Qdo QaU Qfs Qbf QbM Qaq Qc5 Qaj QaK Qct Qak QaP QeE QSk Qax1 QvX QaTd QaYj QaPg QaTc Qavj Qb4 QbB QQ QaS QiO Qab Qai QaO QJ Qol QN QaG2 Qwi QG QaF QvH QKf QqT Qax.
Import QnY Qbcq QafA Qaq0 Qbcr QY Qpf.
Import HostMemory.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68.
Import QbmT QbfF Qbp6 QPb.
Import QGi QBL.
Import Q6p Qah2 Qpo Qap8 Qavn QaAz Qbw7.
Import Qaq5 QaxK Qaq6 QazI QTp Q2p QbS Qdm Qi0 QrS Qv4 QjF Qku QasP Q0P QaAA.
Import QdG QaF QaO QN2 Qase QaAB Qand QbTm QbTn QarA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbqU Qal3.
Theorem charged_or_stopped input ctxt s0 k (byte:word 8)(x y:S) credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w byte)) ->
banked_buffer_head start x ->metered_head x ->reached QG.entry_call start frame_loop x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->gas_potential x credit ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
charged_call start x y pc byte ->
(exists m,gas_potential y m /\m+100<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:aligned_stack en ev rec).
{ refine(aligned_stack_data x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(buffer_data_transfer x en ev eq_refl Buf)Fr Gap)as((Next & Keep) & Ret).
destruct(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
assert(Obs:observed_equal(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal (@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(runnable_or_cleanup (dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(frame_iteration_event(dec_clock x)y j (proj1 Mx) Run W)as(e & Event & _ & _).
assert(Em:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+100<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock x)y j q (proj1 Mx) Run W Event).
- destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez);pose proof(fetched_byte_agrees(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
left;change(spendable(state_frame y)ev+100<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply stopped_cold;exact(caught_stop (dec_clock x) y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:runnable_bit y ev rec<=1)by(unfold runnable_bit;destruct(_ && _)%bool;lia).
refine(nested_amount(dec_clock x)y ev rec tail origin stack credit 100 Nest (conj E(conj R(Qte.spill_chain_memory x(dec_clock x)ev rec _ eq_refl Spill))) Et Rt Obs _ (potential_memory x (dec_clock x) credit eq_refl eq_refl Pot)).
change(spendable y ev+1+runnable_bit y ev rec+100<=spendable(dec_clock x)ev+1+runnable_bit(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
End QcIJ.

Module QdK1.

Import Qt2.
Import Qe8 QmU QmF.

Import Qqk.
Import Qfe Qhk Qs2.

Import QOO QEk QqB.
Import QFp.
Import QXa QIR.
Import Qxp.
Import QSR.
Import QVT.
Import Qvy.
Import Q1Q.









Import QapY.

Import Qaqf.

Import QkS.
Import QNZ.






























Import QzE.
Import Qxc.




Import QanU QIo Qhr.



















Import QakH.
Import Qak7.
Import QzF Qs3 Qah7 Qog QacP.
Import Qph.




Import Qp6.
Import QjZ.






Import Qaml.
Import Qao7.

Import Qko.














Import Q6g.

Import Qjd QIq Qht.
Import Qajz Qak9 Qaik QakI.
Import Qakg Qaaw Q8g QaoD Qapq QapL.


Import QeZ QcD.
Import Qjc Qf1.
Import Qgd QfE.
Import QjC Qj9 Qka QhF.
Import QjE Qg4 Qib.

Import Qg3.
Import Qkb.
Import QjQ.
Import Qkg Qgh.
Import QjN.
Import Qkh Qki.
Import QjS Qei Qe4.
Import QcQ.
Import QkR QjW QkE Qju Qh9 Qjj.
Import Qg5 Qll QmO QkP Qj1.
Import Qrb Qqh Qi8.


Import Qt7 QiS.
Import Qpq Qww.
Import Qod.
Import QwK QwL.
Import QwQ Qwq.
Import Qwl.
Import QamN.
Import Qapo Qns Qnq QmV.
Import Qrv.
Import QrZ QhY QapX Qhe.


Import QJa.
Import QapZ Qapr QNi Qye QSA Qtp.

Import Q4b.
Import QFu.
Import QakJ.
Import Qaj1 Qajg Qacu.

Import Quy Qpi Qes.
Import Qq5 Qw0 Qcy.
Import QAn QU9 QTX.
Import Qqg.
Import Qarb.

Import Qamz Qap2 QIu Qmw.


Import Qsh Qard Q8Q.

Import QeU QkU.

Import QjG Qiv.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg.
Import Qg7.
Import Qgb Qj6.

Import QbQ QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qit Qkr.


Import QgY Qoi.


Import Qnd Ql4 QnQ.
Import Qjl Qjs.
Import Qrs QGp QhO Qgg QuT Qn2.
Import QmK Qie.
Import QBm QbU Qjr.
Import QgU.
Import Qly.
Import QhL.


Import QGc.
Import QGF Qgu.


Import QH6.
Import QDu.
Import QuX QGX.


Import QS3 QTB QhM.
Import Q4t Q1W.
Import Q4I Q5i.
Import Q3m QFy Q39 Q2G Q3r Q4N QD7 Q4s Q0Z QEX QBD QrC QGj Q49 QIk Q4O.
Import QjB QTv QiK QGf.
Import Q22.
Import Q23.
Import QPB.




Import QhE QhP.




Import Qjf.


Import QIF QKi.

Import QMS QNb.
Import QNg.



Import QI7 QOi.
Import QNA QHs.


Import Q9v QKl.
Import QKs Qiw Q00 QAM QiD Qmu.









Import QDW QD1 QDn QE7 QET.



Import QPY QSc QSy.
Import Q2M QapI.


Import QJS.

Import Q6w.

Import Qadf Q9y Qhv Q5b QabI Q3f QjT.

Import Q6S.
Import Qae0 Qag2 Q7E QQI.

Import Q9a QAl Q60 QaaZ QWE.


Import QmA Qky.
Import QFg.
Import QabJ.

Import Qt8.
Import Qag3 Qh0 Qaf5.

Import Qaca QSU.

Import QB6.
Import Quq QsI.
Import Qr0.
Import QCV.
Import QHN Qv7.
Import QEw.

Import QCW QJC.
Import QIA QFF.
Import Qacv Q9w QxP.


Import Qte.


Import Qady Q7V.

Import Qaea.
Import Q5P Qae1.
Import QGU QTo.
Import QacV.
Import QGx.


Import QamU.
Import QAS.


Import QUo QDD QMP.
Import QQn QED.

Import QE1 QLn.

Import QrG.


Import Q9S QLv.
Import QMh Qxv.
Import QyC.

Import Qyx.

Import QIW.
Import QamT QJe QQb.
Import Q5c QVk QUf Q0O.
Import Q9P.
Import QadV.
Import Qadb.


Import QuQ.
Import QPd.

Import QsG QjU Qiy QFM QcM.
Import Qahk.
Import Qag1.


Import QFr QvL.
Import Quz QrS QwF.

Import QPk Qr7.

Import QI8.
Import QqR.



Import Qs5.
Import QacW.

Import QMl.

Import Qacb Q4h Qafh Qahm.
Import QCk QEy QqP.





Import Q7w QaeM Qaha.


Import QXH Qm2 Q2w Q5Z QkK Qjn.
Import QDk.
Import QabK QVF.


Import QpL.

Import Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK QlA.
Import QiQ QEj.
Import QEM.
Import QrH.
Import QyZ QGI.


Import Qxm Qsg.
Import QKI.


Import QGK QjL.


Import Qne Qj4.
Import Q2F.
Import Q93.


Import Qyn.
Import QaeC.
Import QaeD.
Import QaeR.
Import Qafm.


Import QEQ.
Import QUX Qug QqX Qnu QwC.
Import QEv.
Import Qnz.
Import QMv.
Import QIP QTA Q7R QZQ.

Import Q51.
Import QagK.
Import QaoH Q18.


Import QahY.

Import Qrm QahB.

Import QaiN QJx Qaia QahG.
Import QFz Qais.


Import QahH.

Import QGa.
Import Qwm.
Import Qahl QQv.
Import Qac9.
Import QLT QLd.

Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy.
Import Qait Qagl Qaib QaiO Qaji Qvw.
Import QajG QCm.
Import Qhm Q4v QUW Qlc.
Import Qi0.

Import QaiL Q2L.
Import QKv Qakr.
Import Qagm QKV.
Import Qoq Qow QlN QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP QBb.
Import Qk4 QDJ.
Import QpI.

Import QbX.
Import Qtw.
Import QcU QKj Qc2 QHJ.
Import Qqq QKU Qu9.
Import Qg1.
Import Qq0 QAd QdK QeT Qdg QyL.
Import QIp QxK QjA.
Import QtJ Qob.


Import Q89.
Import QMf Qabf.
Import Qabx.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qaby.
Import Qadw Qro.
Import QadN Qadx.
Import Q6R Qakq.
Import Qj7 Qir Qhp QiR.
Import QhC.
Import Qabg Qafg Q7D QyS.
Import Qaf4 Qjv QhH Qaiq Qajh Qf3 QOq QEx QV9 QYy QIc.
Import QdR Qa9 Qh8.
Import QBT QlC Qan4 Qair QMg.
Import QEH QPv QAb Qjg Qai5.

Import Qi9.
Import Qni.
Import Qaip QzB QWR.
Import Qrp.
Import Qamb Qm9 QaoS QaoT QaoU QLp.




Import Qlk Qng QBk QyT Qm1 Qmh QgB.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi.
Import QvQ QcG QrO.



Import Qmy.


Import QgO QfG.

Import QP6 QJj.


Import QSX.

Import QUn.
Import QSa QI0 QT4.
Import QHe QUQ QTj QQh QP7.


Import QvA QrM.
Import QsZ.
Import QB3 Qqz Qec QeQ.
Import QpO.
Import QvV.
Import QvW.
Import QzN QBl Qoc Qtz QiW.
Import QBe QAE.
Import Qku.
Import Qdm QBM.
Import QDN Qvd.
Import QoB.



Import Qof Qck Qx8 QmT.
Import QRQ.
Import QTV.
Import QCa QCP QUA QLa Qkc.
Import QVj.
Import QQu QU2 QRF.
Import QVx QTl QFH Qfu.
Import QadM QQk QtM.
Import QbV Qhn.
Import QaoG QU1 QsS Qlr.

Import Qor QFP.
Import QI5.
Import Q9R Qadv.

Import QTm.
Import Qfw Qhq.


Import QkL Qdi.
Import QanV QJE QtT QMx.
Import QlY.
Import Qw9 Qwk.

Import QqI Qqo.


Import QnL Qqa.
Import Q97 Qfd QsO Qrw.
Import QpZ.
Import Qaj2 Qam7.
Import QYQ.
Import QHj.
Import QqM Qgy Qm4.
Import QfZ Qfj Qkl Qha.
Import Qji QgZ Qj2 QcS Qi1.

Import QjP Qpu.
Import Qdw.
Import QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCe QpA QcP QkD.

Import QsL Qagb Qi2.
Import Qdt QSY QHO.
Import QTu QSI QaiE QaG.
Import Q3M QKO Qsz.
Import QJo QIQ QJv Qp5 QJB Qtm QFe.
Import Qfq QoY QHr.
Import QfX QJk Qrc.
Import QJG QJy.
Import QKc QiX QB4 QJ6.
Import QHu QBq QCz QiU QKE QKh QJ7 Qn0 QJP Qsk QuZ Qh4 QAA Qh7.
Import QMH QMI Qvj QKT.
Import QM0 Qeb.
Import QNe QM5 Qlw.
Import QeN.
Import QlK QNV QM1 QNO Qjq.
Import Q4u Qe7 QOr.
Import QQV QLC.
Import Q7e.
Import Q7y Q6N.
Import Qg2 QdS.
Import Q3Y Q2q.
Import Qej QBf QAv Qa8.
Import Q7f.
Import QanR Qaoh QanS QKS QalQ.
Import QX8 Qan3.
Import QqU Qnl QhB QQ1.
Import Qarm Qaqi Q0N Qno Qapn.

Import Q5q Qaqy.
Import QVE QlI Qqt Q3W QfH QMN QE9.
Import QaQ QEm.
Import QpC QrQ QcJ Qkd.
Import QG7 Qw3 QNI Qlj Qaqh Qii Qpz.
Import Qaln.
Import QIJ QHS Ql3 QGh QzT QiZ.
Import QLj Qhu QQm QarK.
Import Qamp.
Import QMB.

Import QoU.
Import QnT QFs.
Import QGR.
Import QUl Qrj Qam3 Qaqc QYk Qfb Qdk.
Import Qanf QeC.
Import QiT QFD QLO Qo9 QpK Qarf Qfg.
Import QN5 QOd QiJ.
Import Qmz Qwb Qcn Qco QeX.
Import QnN QE6.
Import QGS QqV QGm Qnx Qdy Qwy Qd6 QeE QgH QgN QdN QKw.
Import Qlu Qjy QpP QEs.
Import QsT QrK QeY.
Import QoS QuN QFA Qarp QZr Qip Qo6 Q1J QIg Qqb Qu0 Qd3 Qj8 QhK QahZ.
Import Qpm Qev QK3.
Import Qq8 QiN QeS.
Import Qpk Qqi QxJ.
Import QMK Qhl Quc.
Import QSQ.
Import Qyy QGl QaY Qfp QeA QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh.
Import Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay Qbb Qfa.
Import QeG Qa1 QbI.
Import Qcz Qew Qfc QcI QdX Qbq QaZ.
Import QbR QcH QdF Qdl QcF.
Import Qbc Qcr Qdh QdP Qb9 QdA Qdc.
Import QeJ Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO.
Import QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv.
Import QfA Qd5 QeV Qgc Qge QaP Qf7 Qgf Qcg Qgn Qgl.
Import Qgm Qfr Qek Qgp Qgi QfW Qgq Qgj QfP.
Import QfI QfJ Qb7 Qdz Qgs Qb3 Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr.
Import Qc4 QcV QdM QeH Qet Qd2 QdC.
Import Qe0 QaE Qbj Qcq QcO QaX Qey Qgx QbG QbT.
Import QeL QbJ Qfk Qb8 Qhj Qil Qe9 Qcx QcB.
Import Qe3 Qff Qcb Qb6 Qia Qfy Qx6 Qou Qhw QM6 QES.
Import Qul Qr4 QvU QsV QfB Qcm QI1 QUO.
Import QTb Qe2 QNB QhD QVp QWa QqE QOF QTF.
Import QVq Qqf QPb.
Import QML QKZ QW2 QXd QXF.
Import Qqj Qg0 QbD Qq2 QuC Qkf.
Import Qhf Qa0 Qo3 Qrr QmZ.
Import Qlm Qqe Qr2 Qcc QuK Qk1 Qez Qcv Qem QlU.
Import Qti Qu7 Qvv QvI Qft Qg8 Qjo QbL QbS.
Import Qu8 Qtn Qt1 Qw6 Qwd Qvr Qqw.
Import Qkq Qbg Qvl Qv6 Qi7 Qv1 Qef Qyo.
Import Qt3 Qy5 Qhb Qzy QfC QmQ Qzq QrT.
Import Qur Qqr Qzr QmY.

Import QYw Qak8.
Import QuJ Qamm QalB Qal8 QaeG.


Import QadX Q2i.

Import Qre Qan Qbt.
Import QbH Q7g Q4U Qxd Q2Z Qbo Qb5.
Import Qxn Q9u.
Import Q8y.

Import QRU QEC.
Import Qf2 Q20 Qba.
Import Q7h Qacq.
Import QWN QJl Qadr.
Import Qan1.
Import Qke QanT QamP.

Import Qaps QTP.

Import QPl.

Import Qok QaqA Qks.
Import QaqC.
Import Q28 Qaqj Qaf.
Import QaqT QaqU Qagd QwA Qjp.
Import Qarq Qarr QaqB Qp7.
Import QarM QarN.
Import Qars QGY QahC Qan5.
Import QarO.
Import Qpb Q65 Qav QjF.
Import QkG QarP.
Import Qaqk.

Import Qast.
Import Qas1 Qmk QdL.
Import Qas2.

Import Qank Qanl.
Import QaT Qat QgS Qau Qbn Qda Qdj Qcs.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP QaB.
Import QF2 Qi4.
Import Qzo QqD.

Import QcX.
Import QnS Qih QOL.
Import Qee.
Import Qa3 Qh3 QDC Qgo Qa2 QbK Qbw Qbe QaR.
Import Qai6 QH1 QsX QbP Qeu.
Import Qafo.
Import Qpo QBY.

Import QNX Qe6 Qar4.
Import Qa6 QbN Qax.
Import QapH.
Import QrD Qak4 QaaR Qaeq Qaaf Qbu QaL QgT QgF QdG QrL QJA.
Import QmM Qa5 Qbs.

Import QPT QVG QS0 QZz QOW Q98 QIK.
Import Qalb.
Import Qya QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.
Import QmG QXE QhT QDQ QDo Qeg.
Import QarL QI3 QJX Qar2 Qmt Qrk.
Import QpV.
Import Qij.
Import Qj3 QJn.
Import Qwo QIT QI9 Qd1 QaJ Qcf Qbl Qca.
Import Qfx QaD.
Import QaqN.
Import Q1H Qaqv Qal7.
Import Q3q.
Import QLE QLu.
Import Q15 Qar1.
Import QgW.

Import QIG Qaoi.

Import Qf8 Qc6 QeK Qp8 Qim Qcu.
Import Q48.

Import QWO.
Import QQC QawG.
Import Qbd Q1z Qaw Qam.
Import QFE Qbu1.

Import QWP QVr.
Import Qanh Qbho QaWv QGw.
Import Qdp QGg.
Import Qbk Qbi QPa QaNY.
Import QcN QhN QcT QdZ Qbr QaV QdU Qbm.
Import Qbft Q0L Q7W QL1 Qwu QsP Qc1.
Import Qcd.
Import QauS QaXT QaFL.
Import QaqV Qam4 Qamn.

Import QQo.
Import Q1O QaW2.

Import Qna QmR QaoK QaNp.
Import QPq QaEA Qjm Qaf9 Qawt Qakz QeP Qanj QiH QaVC QgC QaW Qalc Qtl QaH.
Import QawN QSk QM3 Qbwe Q0T QEz.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics Parameters.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs.
Import Qbwf QaYj QaG2.
Import Q6p QGi QBL.
Import Q68 QaiA QQv QJf QhI.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition gas_drop {F}(h t:state 64 F)ev:=spendable t ev+100<=spendable h ev.
Lemma gas_drop_data {F}(h x y:state 64 F)ev:memory_globals y=memory_globals x ->gas_drop h x ev ->gas_drop h y ev.
Proof. intro Eq;unfold gas_drop,spendable,cell_nat,gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). Qed.
Lemma gas_drop_tail {F}(h x y:state 64 F)ev rec:gas_drop h x ev ->metered_stack x y ev rec ->gas_drop h y ev.
Proof. intros A (_ & B);unfold gas_drop in *;lia. Qed.

 
Lemma charge_call_exact {F} e c (x u:state 64 F)ev:
mapped x ->frame_record ev ->active_child x ev ->eval x e=Some(ValWord c) ->
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[e],x)=(None,u) ->
spendable u ev+w2n c=spendable x ev.
Proof.
intros M Fr V Arg Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & A & L & E & _ & ->).
cbn[extra.OPT_MMAP]in A;rewrite Arg in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L)as(amount & Ev & W & ->).
injection Ev as <-.
exact(charge_spendable(set_locals ls(dec_clock x))z ev c v M Fr V W E).
Qed.

Lemma light_pop_return {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q rv:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=((Some(panSem.Return rv)),t) ->
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
evaluate(q,u)=((Some(panSem.Return rv)),last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ [] q _ Site E Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)).
exact(meter_untouched ev i Fr I). }
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(stack_inv_q body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)];[|discriminate Bad].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_access_return {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q rv:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=((Some(panSem.Return rv)),t) ->
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
(forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell u ev i=gas_cell s ev i) /\
(w=n2w 100 \/w=n2w 3000) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=((Some(panSem.Return rv)),last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q _ Site E Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(light_bal_inv_data o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->gas_cell z ev i=gas_cell s ev i).
{ intros i I; refine(reader_invocation body start (fun u=>gas_cell u ev i=gas_cell s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)];[|discriminate Bad].
assert(W:exists w,v=ValWord w /\(w=n2w 100 \/w=n2w 3000)).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;(split;[exact Ev|auto]). }
destruct W as(w & -> & Price).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(light_bal_inv_frame o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj Price(conj eq_refl(conj Tail Ft))))] ]].
Qed.

Lemma charge_never_returns {F} args (x y:state 64 F)v:
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")args,x)=(Some(panSem.Return v),y) ->False.
Proof.
intro E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & p & ls & rt & v0 & z & _ & _ & _ & Bad & _);discriminate Bad.
Qed.

Theorem light_tail_drop input ctxt s0 k fb T h t rv lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function metered_call 3)T=true ->
(forall (x:S) c,has_word x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->exists amt,eval x (panLang.Var Local(strlit "c"))=Some(ValWord amt) /\100<=w2n amt) ->
reached QG.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=((Some(panSem.Return rv)),t) ->lower<=clock t ->
len_aligned h ev ->gas_drop h t ev.
Proof.
intros D start Shape Ct Amount Root Bh U P Run Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
set(r:=Some(panSem.Return rv))in *;assert(Good:finish_or_error r)by exact Logic.I;assert(Lf:launch_flow r)by exact Logic.I.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:metered_stack h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_return _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ rv Ms S0 Bh Run)
as(u1 & l1 & S1 & M1 & B1 & K1 & R1 & F1).
apply(gas_drop_data h l1 t ev (f_equal (@memory_globals _) F1)).
pose proof(metered_fields h h u1 ev rec Mh (proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(light_mask_meter _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & K2 & A2 & _ & R2 & F2).
apply(gas_drop_data h l2 l1 ev (f_equal (@memory_globals _) F2)).
pose proof(metered_fields h u1 u2 ev rec G1 (proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_return _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ rv Ms S2 B2 R2)
as(u3 & l3 & c & S3 & M3 & B3 & K3 & Price & Loc3 & R3 & F3).
apply(gas_drop_data h l3 l2 ev (f_equal (@memory_globals _) F3)).
pose proof(metered_fields h u2 u3 ev rec G2 (proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Fee:checked_effects(effect_function metered_call 2)bal_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & Ro)|(u4 & E & S4 & R4)].
{ injection Ro as <-;exfalso;exact(charge_never_returns _ _ _ _ E). }
destruct(stack_target_qbb u3 u4 h ev rec bal_charge 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & _).
pose proof(metered_chain h u3 u4 ev rec G3 (metered_phrase bal_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1 G3) E Logic.I))as Gh.
assert(Drop:gas_drop h u4 ev).
{ destruct(Amount u3 c C3 Price)as(amt & Arg & Pos).
pose proof(charge_call_exact _ amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Arg E)as Paid.
pose proof(proj2 G3)as Before;unfold gas_drop;lia. }
assert(G4:metered_stack u4 u4 ev rec)by exact(conj(proj1 Gh)(N.le_refl _)).
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & Ro)|(u5 & E5 & S5 & R5)].
{ injection Ro as <-;exfalso;exact(bal_warm_stops u4 l3 _ M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
pose proof(light_warm_above u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:metered_stack u4 u5 ev rec).
{ apply(metered_fields u4 u4 u5 ev rec G4 (proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)].
2:{ discriminate Bad. } apply(gas_drop_data h last l3 ev (f_equal (@memory_globals _)Ft)).
pose proof(qbb_frame h u5 en ev rec eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_light input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:metered_stack u4 z ev rec).
{ apply(metered_fields u4 en z ev rec (metered_data u4 u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
exact(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia) ltac:(rewrite Slot by exact I;lia) U P Body ltac:(lia)). }
pose proof(metered_data u4 z u6 ev rec eq_refl Z)as G6.
refine(gas_drop_tail h u4 last ev rec Drop _);exact(metered_chain u4 u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.

Theorem light_ext_drop input ctxt s0 k fb e chg T h t rv lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function metered_call 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->checked_effects(effect_function metered_call 2)chg=true ->
chg=panLang.Call(Some(None,None))(strlit "charge_gas")[e] ->
(forall (x:S) c,has_word x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->exists amt,eval x e=Some(ValWord amt) /\100<=w2n amt) ->
storage_key_order bs tx ->
reached QG.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=((Some(panSem.Return rv)),t) ->lower<=clock t ->
len_aligned h ev ->gas_drop h t ev.
Proof.
intros D start Shape Ct Cc Ka Kc Fee Shc Amount Order Root Bh Sponge U P Run Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
set(r:=Some(panSem.Return rv))in *;assert(Good:finish_or_error r)by exact Logic.I;assert(Lf:launch_flow r)by exact Logic.I.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:metered_stack h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(light_pop_return _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ rv Ms S0 Bh Run)
as(u1 & l1 & S1 & M1 & B1 & K1 & R1 & F1).
apply(gas_drop_data h l1 t ev (f_equal (@memory_globals _) F1)).
pose proof(metered_fields h h u1 ev rec Mh (proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(light_mask_meter _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & K2 & A2 & _ & R2 & F2).
apply(gas_drop_data h l2 l1 ev (f_equal (@memory_globals _) F2)).
pose proof(metered_fields h u1 u2 ev rec G1 (proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(light_access_return _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ rv Ms S2 B2 R2)
as(u3 & l3 & c & S3 & M3 & B3 & K3 & Price & Loc3 & R3 & F3).
apply(gas_drop_data h l3 l2 ev (f_equal (@memory_globals _) F3)).
pose proof(metered_fields h u2 u3 ev rec G2 (proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & Ro)|(u4 & E & S4 & R4)].
{ injection Ro as <-;exfalso;rewrite Shc in E;exact(charge_never_returns _ _ _ _ E). }
destruct(stack_target_qbb u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & _).
pose proof(metered_chain h u3 u4 ev rec G3 (metered_phrase chg u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1 G3) E Logic.I))as Gh.
assert(Drop:gas_drop h u4 ev).
{ destruct(Amount u3 c C3 Price)as(amt & Arg & Pos).
pose proof(charge_call_exact _ amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Arg(eq_ind _ (fun q=>evaluate(q,u3)=(None,u4))E _ Shc))as Paid.
pose proof(proj2 G3)as Before;unfold gas_drop;lia. }
assert(G4:metered_stack u4 u4 ev rec)by exact(conj(proj1 Gh)(N.le_refl _)).
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & Ro)|(u5 & E5 & S5 & R5)].
{ injection Ro as <-;exfalso;exact(bal_warm_stops u4 l3 _ M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
pose proof(light_warm_cache u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c _ M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
pose proof(light_warm_above u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:metered_stack u4 u5 ev rec).
{ apply(metered_fields u4 u4 u5 ev rec G4 (proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & Bad & Ft)].
2:{ discriminate Bad. } apply(gas_drop_data h last l3 ev (f_equal (@memory_globals _)Ft)).
pose proof(qbb_frame h u5 en ev rec eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz & _).
assert(Cache:linked_code_cache en tx(block_key_address bs)).
{ exact(linked_cache_state_frame u5 en _ _ eq_refl Cache5). }
assert(Z:metered_stack u4 z ev rec).
{ apply(metered_fields u4 en z ev rec (metered_data u4 u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold gas_cell.
refine(light_ext_high input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Gap Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
Cache(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr
ltac:(rewrite Off;change(w2n heap_limit)with scratchStart;lia) ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia) Body _ _).
rewrite Slot by exact I;lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(metered_data u4 z u6 ev rec eq_refl Z)as G6.
refine(gas_drop_tail h u4 last ev rec Drop _);exact(metered_chain u4 u6 last ev rec G6 (metered_phrase T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
End QdK1.

Module QcIK.

Import Qt2.
Import Qe8 QmU QmF.

Import Qqk.
Import Qfe Qhk Qs2.

Import QOO QEk QqB.
Import QFp.
Import QXa QIR.
Import Qxp.
Import QSR.
Import QVT.
Import Qvy.
Import Q1Q.









Import QapY.

Import Qaqf.

Import QkS.
Import QNZ.






























Import QzE.
Import Qxc.




Import QanU QIo Qhr.



















Import QakH.
Import Qak7.
Import QzF Qs3 Qah7 Qog QacP.
Import Qph.




Import Qp6.
Import QjZ.






Import Qaml.
Import Qao7.

Import Qko.














Import Q6g.

Import Qjd QIq Qht.
Import Qajz Qak9 Qaik QakI.
Import Qakg Qaaw Q8g QaoD Qapq QapL.


Import QeZ QcD.
Import Qjc Qf1.
Import Qgd QfE.
Import QjC Qj9 Qka QhF.
Import QjE Qg4 Qib.

Import Qg3.
Import Qkb.
Import QjQ.
Import Qkg Qgh.
Import QjN.
Import Qkh Qki.
Import QjS Qei Qe4.
Import QcQ.
Import QkR QjW QkE Qju Qh9 Qjj.
Import Qg5 Qll QmO QkP Qj1.
Import Qrb Qqh Qi8.


Import Qt7 QiS.
Import Qpq Qww.
Import Qod.
Import QwK QwL.
Import QwQ Qwq.
Import Qwl.
Import QamN.
Import Qapo Qns Qnq QmV.
Import Qrv.
Import QrZ QhY QapX Qhe.


Import QJa.
Import QapZ Qapr QNi Qye QSA Qtp.

Import Q4b.
Import QFu.
Import QakJ.
Import Qaj1 Qajg Qacu.

Import Quy Qpi Qes.
Import Qq5 Qw0 Qcy.
Import QAn QU9 QTX.
Import Qqg.
Import Qarb.

Import Qamz Qap2 QIu Qmw.


Import Qsh Qard Q8Q.

Import QeU QkU.

Import QjG Qiv.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg.
Import Qg7.
Import Qgb Qj6.

Import QbQ QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qig Qd0 Qci QjD Qjh.

Import Qer QlZ QlT Qld.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qit Qkr.


Import QgY Qoi.


Import Qnd Ql4 QnQ.
Import Qjl Qjs.
Import Qrs QGp QhO Qgg QuT Qn2.
Import QmK Qie.
Import QBm QbU Qjr.
Import QgU.
Import Qly.
Import QhL.


Import QGc.
Import QGF Qgu.


Import QH6.
Import QDu.
Import QuX QGX.


Import QS3 QTB QhM.
Import Q4t Q1W.
Import Q4I Q5i.
Import Q3m QFy Q39 Q2G Q3r Q4N QD7 Q4s Q0Z QEX QBD QrC QGj Q49 QIk Q4O.
Import QjB QTv QiK QGf.
Import Q22.
Import Q23.
Import QPB.




Import QhE QhP.




Import Qjf.


Import QIF QKi.

Import QMS QNb.
Import QNg.



Import QI7 QOi.
Import QNA QHs.


Import Q9v QKl.
Import QKs Qiw Q00 QAM QiD Qmu.









Import QDW QD1 QDn QE7 QET.



Import QPY QSc QSy.
Import Q2M QapI.


Import QJS.

Import Q6w.

Import Qadf Q9y Qhv Q5b QabI Q3f QjT.

Import Q6S.
Import Qae0 Qag2 Q7E QQI.

Import Q9a QAl Q60 QaaZ QWE.


Import QmA Qky.
Import QFg.
Import QabJ.

Import Qt8.
Import Qag3 Qh0 Qaf5.

Import Qaca QSU.

Import QB6.
Import Quq QsI.
Import Qr0.
Import QCV.
Import QHN Qv7.
Import QEw.

Import QCW QJC.
Import QIA QFF.
Import Qacv Q9w QxP.


Import Qte.


Import Qady Q7V.

Import Qaea.
Import Q5P Qae1.
Import QGU QTo.
Import QacV.
Import QGx.


Import QamU.
Import QAS.


Import QUo QDD QMP.
Import QQn QED.

Import QE1 QLn.

Import QrG.


Import Q9S QLv.
Import QMh Qxv.
Import QyC.

Import Qyx.

Import QIW.
Import QamT QJe QQb.
Import Q5c QVk QUf Q0O.
Import Q9P.
Import QadV.
Import Qadb.


Import QuQ.
Import QPd.

Import QsG QjU Qiy QFM QcM.
Import Qahk.
Import Qag1.


Import QFr QvL.
Import Quz QrS QwF.

Import QPk Qr7.

Import QI8.
Import QqR.



Import Qs5.
Import QacW.

Import QMl.

Import Qacb Q4h Qafh Qahm.
Import QCk QEy QqP.





Import Q7w QaeM Qaha.


Import QXH Qm2 Q2w Q5Z QkK Qjn.
Import QDk.
Import QabK QVF.


Import QpL.

Import Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK QlA.
Import QiQ QEj.
Import QEM.
Import QrH.
Import QyZ QGI.


Import Qxm Qsg.
Import QKI.


Import QGK QjL.


Import Qne Qj4.
Import Q2F.
Import Q93.


Import Qyn.
Import QaeC.
Import QaeD.
Import QaeR.
Import Qafm.


Import QEQ.
Import QUX Qug QqX Qnu QwC.
Import QEv.
Import Qnz.
Import QMv.
Import QIP QTA Q7R QZQ.

Import Q51.
Import QagK.
Import QaoH Q18.


Import QahY.

Import Qrm QahB.

Import QaiN QJx Qaia QahG.
Import QFz Qais.


Import QahH.

Import QGa.
Import Qwm.
Import Qahl QQv.
Import Qac9.
Import QLT QLd.

Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy.
Import Qait Qagl Qaib QaiO Qaji Qvw.
Import QajG QCm.
Import Qhm Q4v QUW Qlc.
Import Qi0.

Import QaiL Q2L.
Import QKv Qakr.
Import Qagm QKV.
Import Qoq Qow QlN QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP QBb.
Import Qk4 QDJ.
Import QpI.

Import QbX.
Import Qtw.
Import QcU QKj Qc2 QHJ.
Import Qqq QKU Qu9.
Import Qg1.
Import Qq0 QAd QdK QeT Qdg QyL.
Import QIp QxK QjA.
Import QtJ Qob.


Import Q89.
Import QMf Qabf.
Import Qabx.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qaby.
Import Qadw Qro.
Import QadN Qadx.
Import Q6R Qakq.
Import Qj7 Qir Qhp QiR.
Import QhC.
Import Qabg Qafg Q7D QyS.
Import Qaf4 Qjv QhH Qaiq Qajh Qf3 QOq QEx QV9 QYy QIc.
Import QdR Qa9 Qh8.
Import QBT QlC Qan4 Qair QMg.
Import QEH QPv QAb Qjg Qai5.

Import Qi9.
Import Qni.
Import Qaip QzB QWR.
Import Qrp.
Import Qamb Qm9 QaoS QaoT QaoU QLp.




Import Qlk Qng QBk QyT Qm1 Qmh QgB.
Import QD6 Qli Qhx QtE QqZ Qrz Qvi.
Import QvQ QcG QrO.



Import Qmy.


Import QgO QfG.

Import QP6 QJj.


Import QSX.

Import QUn.
Import QSa QI0 QT4.
Import QHe QUQ QTj QQh QP7.


Import QvA QrM.
Import QsZ.
Import QB3 Qqz Qec QeQ.
Import QpO.
Import QvV.
Import QvW.
Import QzN QBl Qoc Qtz QiW.
Import QBe QAE.
Import Qku.
Import Qdm QBM.
Import QDN Qvd.
Import QoB.



Import Qof Qck Qx8 QmT.
Import QRQ.
Import QTV.
Import QCa QCP QUA QLa Qkc.
Import QVj.
Import QQu QU2 QRF.
Import QVx QTl QFH Qfu.
Import QadM QQk QtM.
Import QbV Qhn.
Import QaoG QU1 QsS Qlr.

Import Qor QFP.
Import QI5.
Import Q9R Qadv.

Import QTm.
Import Qfw Qhq.


Import QkL Qdi.
Import QanV QJE QtT QMx.
Import QlY.
Import Qw9 Qwk.

Import QqI Qqo.


Import QnL Qqa.
Import Q97 Qfd QsO Qrw.
Import QpZ.
Import Qaj2 Qam7.
Import QYQ.
Import QHj.
Import QqM Qgy Qm4.
Import QfZ Qfj Qkl Qha.
Import Qji QgZ Qj2 QcS Qi1.

Import QjP Qpu.
Import Qdw.
Import QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCe QpA QcP QkD.

Import QsL Qagb Qi2.
Import Qdt QSY QHO.
Import QTu QSI QaiE QaG.
Import Q3M QKO Qsz.
Import QJo QIQ QJv Qp5 QJB Qtm QFe.
Import Qfq QoY QHr.
Import QfX QJk Qrc.
Import QJG QJy.
Import QKc QiX QB4 QJ6.
Import QHu QBq QCz QiU QKE QKh QJ7 Qn0 QJP Qsk QuZ Qh4 QAA Qh7.
Import QMH QMI Qvj QKT.
Import QM0 Qeb.
Import QNe QM5 Qlw.
Import QeN.
Import QlK QNV QM1 QNO Qjq.
Import Q4u Qe7 QOr.
Import QQV QLC.
Import Q7e.
Import Q7y Q6N.
Import Qg2 QdS.
Import Q3Y Q2q.
Import Qej QBf QAv Qa8.
Import Q7f.
Import QanR Qaoh QanS QKS QalQ.
Import QX8 Qan3.
Import QqU Qnl QhB QQ1.
Import Qarm Qaqi Q0N Qno Qapn.

Import Q5q Qaqy.
Import QVE QlI Qqt Q3W QfH QMN QE9.
Import QaQ QEm.
Import QpC QrQ QcJ Qkd.
Import QG7 Qw3 QNI Qlj Qaqh Qii Qpz.
Import Qaln.
Import QIJ QHS Ql3 QGh QzT QiZ.
Import QLj Qhu QQm QarK.
Import Qamp.
Import QMB.

Import QoU.
Import QnT QFs.
Import QGR.
Import QUl Qrj Qam3 Qaqc QYk Qfb Qdk.
Import Qanf QeC.
Import QiT QFD QLO Qo9 QpK Qarf Qfg.
Import QN5 QOd QiJ.
Import Qmz Qwb Qcn Qco QeX.
Import QnN QE6.
Import QGS QqV QGm Qnx Qdy Qwy Qd6 QeE QgH QgN QdN QKw.
Import Qlu Qjy QpP QEs.
Import QsT QrK QeY.
Import QoS QuN QFA Qarp QZr Qip Qo6 Q1J QIg Qqb Qu0 Qd3 Qj8 QhK QahZ.
Import Qpm Qev QK3.
Import Qq8 QiN QeS.
Import Qpk Qqi QxJ.
Import QMK Qhl Quc.
Import QSQ.
Import Qyy QGl QaY Qfp QeA QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh.
Import Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay Qbb Qfa.
Import QeG Qa1 QbI.
Import Qcz Qew Qfc QcI QdX Qbq QaZ.
Import QbR QcH QdF Qdl QcF.
Import Qbc Qcr Qdh QdP Qb9 QdA Qdc.
Import QeJ Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO.
Import QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv.
Import QfA Qd5 QeV Qgc Qge QaP Qf7 Qgf Qcg Qgn Qgl.
Import Qgm Qfr Qek Qgp Qgi QfW Qgq Qgj QfP.
Import QfI QfJ Qb7 Qdz Qgs Qb3 Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeO Qb2 Qgr.
Import Qc4 QcV QdM QeH Qet Qd2 QdC.
Import Qe0 QaE Qbj Qcq QcO QaX Qey Qgx QbG QbT.
Import QeL QbJ Qfk Qb8 Qhj Qil Qe9 Qcx QcB.
Import Qe3 Qff Qcb Qb6 Qia Qfy Qx6 Qou Qhw QM6 QES.
Import Qul Qr4 QvU QsV QfB Qcm QI1 QUO.
Import QTb Qe2 QNB QhD QVp QWa QqE QOF QTF.
Import QVq Qqf QPb.
Import QML QKZ QW2 QXd QXF.
Import Qqj Qg0 QbD Qq2 QuC Qkf.
Import Qhf Qa0 Qo3 Qrr QmZ.
Import Qlm Qqe Qr2 Qcc QuK Qk1 Qez Qcv Qem QlU.
Import Qti Qu7 Qvv QvI Qft Qg8 Qjo QbL QbS.
Import Qu8 Qtn Qt1 Qw6 Qwd Qvr Qqw.
Import Qkq Qbg Qvl Qv6 Qi7 Qv1 Qef Qyo.
Import Qt3 Qy5 Qhb Qzy QfC QmQ Qzq QrT.
Import Qur Qqr Qzr QmY.

Import QYw Qak8.
Import QuJ Qamm QalB Qal8 QaeG.


Import QadX Q2i.

Import Qre Qan Qbt.
Import QbH Q7g Q4U Qxd Q2Z Qbo Qb5.
Import Qxn Q9u.
Import Q8y.

Import QRU QEC.
Import Qf2 Q20 Qba.
Import Q7h Qacq.
Import QWN QJl Qadr.
Import Qan1.
Import Qke QanT QamP.

Import Qaps QTP.

Import QPl.

Import Qok QaqA Qks.
Import QaqC.
Import Q28 Qaqj Qaf.
Import QaqT QaqU Qagd QwA Qjp.
Import Qarq Qarr QaqB Qp7.
Import QarM QarN.
Import Qars QGY QahC Qan5.
Import QarO.
Import Qpb Q65 Qav QjF.
Import QkG QarP.
Import Qaqk.

Import Qast.
Import Qas1 Qmk QdL.
Import Qas2.

Import Qank Qanl.
Import QaT Qat QgS Qau Qbn Qda Qdj Qcs.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX.
Import Qvx Qe5 QxS.
Import MessageFields QgP QaB.
Import QF2 Qi4.
Import Qzo QqD.

Import QcX.
Import QnS Qih QOL.
Import Qee.
Import Qa3 Qh3 QDC Qgo Qa2 QbK Qbw Qbe QaR.
Import Qai6 QH1 QsX QbP Qeu.
Import Qafo.
Import Qpo QBY.

Import QNX Qe6 Qar4.
Import Qa6 QbN Qax.
Import QapH.
Import QrD Qak4 QaaR Qaeq Qaaf Qbu QaL QgT QgF QdG QrL QJA.
Import QmM Qa5 Qbs.

Import QPT QVG QS0 QZz QOW Q98 QIK.
Import Qalb.
Import Qya QJ3.
Import QB7 QT6.
Import QUe.
Import QNG.
Import QmG QXE QhT QDQ QDo Qeg.
Import QarL QI3 QJX Qar2 Qmt Qrk.
Import QpV.
Import Qij.
Import Qj3 QJn.
Import Qwo QIT QI9 Qd1 QaJ Qcf Qbl Qca.
Import Qfx QaD.
Import QaqN.
Import Q1H Qaqv Qal7.
Import Q3q.
Import QLE QLu.
Import Q15 Qar1.
Import QgW.

Import QIG Qaoi.

Import Qf8 Qc6 QeK Qp8 Qim Qcu.
Import Q48.

Import QWO.
Import QQC QawG.
Import Qbd Q1z Qaw Qam.
Import QFE Qbu1.

Import QWP QVr.
Import Qanh Qbho QaWv QGw.
Import Qdp QGg.
Import Qbk Qbi QPa QaNY.
Import QcN QhN QcT QdZ Qbr QaV QdU Qbm.
Import Qbft Q0L Q7W QL1 Qwu QsP Qc1.
Import Qcd.
Import QauS QaXT QaFL.
Import QaqV Qam4 Qamn.

Import QQo.
Import Q1O QaW2.

Import Qna QmR QaoK QaNp.
Import QPq QaEA Qjm Qaf9 Qawt Qakz QeP Qanj QiH QaVC QgC QaW Qalc Qtl QaH.
Import QawN QSk QM3 Qbwe Q0T QEz.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics Parameters.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs.
Import Qbwf QaYj QaG2.
Import QGi QBL.
Import Q68 Q6p QaiA Qbw6 Qaq6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import QdK1.

Theorem account_body_amount (op:account_operation) input ctxt s0 k lower (s t:S) ev rec z rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->(op=ReadBalance \/op=ReadHash) ->
eval s frame_opcode_fetch=Some(ValWord(account_opcode op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head s ev rec ->len_aligned s ev ->
evaluate(dispatcher,dispatch_entry s(account_opcode op))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al Disp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & LF & LH).
assert(Route:exists cost,dispatch_route (account_opcode op) dispatcher=Some(cost,Some(nullary_leaf(account_name op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(account_name op)=Some([],(function_body(account_handler op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Route Fn (reached_root _ _) Fetch Ms Run)as Hit.
refine(Qal3.nullary_dispatch_amount s z _ _ _ rv ev Route Fn Ms _ Disp).
intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(account_opcode op))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
assert(Amount:forall (x:S) c,has_word x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->
exists amt,eval x (panLang.Var Local(strlit "c"))=Some(ValWord amt) /\100<=w2n amt).
{ intros x c C Which0;exists c;split;[exact C|destruct Which0 as[->| ->];vm_compute;discriminate]. }
change(gas_drop h y ev);destruct Which as[->| ->].
- exact(light_tail_drop input ctxt s0 k _ bal_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tail_meter_checks) Amount Site Bh U P Body Time Al).
- exact(light_tail_drop input ctxt s0 k _ QpU.hash_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tail_meter_checks) Amount Site Bh U P Body Time Al).
Qed.

Example size_charge_shape:size_charge=
panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Op asm.Add[panLang.Var Local(strlit "c");Const(n2w 100)]].
Proof. vm_compute;reflexivity. Qed.

 
Theorem size_body_amount input ctxt s0 k lower (s t:S) ev rec z rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 59)) ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head s ev rec ->len_aligned s ev ->
evaluate(dispatcher,dispatch_entry s(n2w 59))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Head Al Disp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & LF & LH).
assert(Route:exists cost,dispatch_route(n2w 59)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_extcodesize"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(strlit "op_extcodesize")=Some([],(function_body guestFn_op_extcodesize,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Route Fn (reached_root _ _) Fetch Ms Run)as Hit.
refine(Qal3.nullary_dispatch_amount s z _ _ _ rv ev Route Fn Ms _ Disp).
intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 59))))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
pose proof(proj1(proj2 LF))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)).
assert(Amount:forall (x:S) c,has_word x(strlit "c")c ->(c=n2w 100 \/c=n2w 3000) ->
exists amt,eval x (panLang.Op asm.Add[panLang.Var Local(strlit "c");Const(n2w 100)])=Some(ValWord amt) /\100<=w2n amt).
{ intros x c C Which0;unfold has_word in C;cbn[eval extra.OPT_MMAP];rewrite C;
destruct Which0 as[->| ->];eexists;(split;[reflexivity|vm_compute;discriminate]). }
destruct size_checks as(_ & Cc & Ka & Kc);destruct size_meter_checks as(Ct & Fee).
change(gas_drop h y ev).
exact(light_ext_drop input ctxt s0 k _ _ size_charge size_tail h y v lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct Cc Ka Kc Fee size_charge_shape Amount Order Site Bh Floor U P Body Time Al).
Qed.
End QcIK.

Module QcIL.
Import QbhG.







Import Qalb QaY.
Import QiC QgY Qay Qdy Q3q QbbZ Qamn Qre.
Import QWE QHy Qim QBY.
Import QaGS Qbi.
Import QazX QeK Qna.
Import Qa6Y Qa0F.
Import Qamb Qa6Z.

Import QbfB.

Import QaAm Qav Qcdo Qcdp.
Import QaG3.
Import QEH Qtl Qeg Qt8 Qrp QeP.
Import Qa4w Qic Qcdq Qcdr Qbwf QaW2 Qax.
Import QbvC.
Import QZA Q1g Qpz Qyx Qalc Qan Qbt.


Import QaXW QaZp QawN QSk QM3 QbDp QbDq Q0T QEz.
Import Q1O QafA QVl Qij.
Import QfH Qbnh QmG QzU Q7N.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics Parameters.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs.
Import Qax1.
Import Q68 Q6p QGi QBL.
Import QajN QaVy QNL QJf QhV Qpo Qbw6 Qavn Qap8 Qaq6 QaAy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fits_nil {F}(s:state 64 F):fits[]s.
Proof. intros x i Q;discriminate Q. Qed.
Example cost_range:result_range(strlit "add_sat")(List.map(erange 6[(strlit "acc",(100,3000));(strlit "w",(0,576460752303423487))])
[panLang.Op asm.Add[panLang.Var Local(strlit "acc");panLang.Const(n2w 100);Panop Mul[panLang.Const(n2w 3);panLang.Var Local(strlit "w")]];
panLang.RField 0(panLang.Var Local(strlit "x"))])=Some(200,18446744073709551615).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_returned {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->returned r ->
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept s u ev /\locals u=locals s |+ (key,w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Rt;assert(Fl:finish_or_error r)by(destruct r as[[]|];cbn in *;tauto).
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:kept s z ev).
{ intros i I;pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)).
exact(meter_untouched ev i Fr I). }
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(stack_inv_q body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[|destruct Rt].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma reader_returned {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh f es q r:
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->returned r ->
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept s u ev /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last /\
(forall env i,fits env s ->result_range f(List.map(erange 6 env)es)=Some i ->exists n,w=ValWord n /\in_range n i).
Proof.
intros Ar Mst Site Bs E Rt;assert(Fl:finish_or_error r)by(destruct r as[[]|];cbn in *;tauto).
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.

destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=fun y:state 64 F=>light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b y /\kept s y ev).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx (B & P);split;[exact(light_bal_inv_data o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|intros i I;unfold gas_cell;rewrite(f_equal (@fst _ _) Ex:memory y=memory x);exact(P i I)]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (conj Bs(fun _ _=>eq_refl)) Entry Body Fl0)as(Qz & Slot).
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
- exists (set_var key v(set_locals(locals s)z)),last,v.
refine(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(light_bal_inv_frame o z (set_var key v(set_locals(locals s)z)) ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail(conj Ft _))))))).
intros env i Fit R;destruct Entry as(vs & A & L & _);exact(result_sound s z f es vs bd ls rt v env i Ms Fit A L Body R).
- destruct Rt.
Qed.

Theorem bindings_returned {F}(h t:state 64 F) q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
mapped h ->light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->returned r ->
exists u last c,reached(copy_bindings q)h q u /\mapped u /\light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept h u ev /\has_word u(strlit "addr")(ev+n2w 240)%w /\(has_word u(strlit "acc")c /\exists k,has_word u(strlit "cost")k /\100<=w2n k) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ms Bh Run Rt;assert(Good:finish_or_error r)by(destruct r as[[]|];cbn in *;tauto).
set(Post:=fun t:state 64 F=> exists u last c,reached(copy_bindings q)h q u /\mapped u /\light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
kept h u ev /\has_word u(strlit "addr")(ev+n2w 240)%w /\(has_word u(strlit "acc")c /\exists k,has_word u(strlit "cost")k /\100<=w2n k) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame (u & last & c & A & M & I & Ptr & D & C & E & Eq).
exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(pop_returned _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Rt)
as(u1 & l1 & v1 & S1 & M1 & B1 & P1 & L1 & R1 & F1).
apply(Back _ _ F1).
destruct(light_mask_meter _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & P2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(kept_trans _ _ _ _ P1 P2)as K_;clear P2;rename K_ into P2.
destruct(pop_returned _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Rt)
as(u3 & l3 & v3 & S3 & M3 & B3 & P3 & L3 & R3 & F3).
apply(Back _ _ F3).
pose proof(kept_trans _ _ _ _ P2 P3)as K_;clear P3;rename K_ into P3.
destruct(pop_returned _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Rt)
as(u4 & l4 & v4 & S4 & M4 & B4 & P4 & L4 & R4 & F4).
apply(Back _ _ F4).
pose proof(kept_trans _ _ _ _ P3 P4)as K_;clear P4;rename K_ into P4.
destruct(pop_returned _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Rt)
as(u5 & l5 & v5 & S5 & M5 & B5 & P5 & L5 & R5 & F5).
apply(Back _ _ F5).
pose proof(kept_trans _ _ _ _ P4 P5)as K_;clear P5;rename K_ into P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "sat_word") _ _ r Ar6 Ms S5 B5 R5 Rt)
as(u6 & l6 & v6 & S6 & M6 & B6 & P6 & L6 & R6 & F6 & N6).
apply(Back _ _ F6).
pose proof(kept_trans _ _ _ _ P5 P6)as K_;clear P6;rename K_ into P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "words_of") _ _ r Ar7 Ms S6 B6 R6 Rt)
as(u7 & l7 & v7 & S7 & M7 & B7 & P7 & L7 & R7 & F7 & N7).
destruct(N7[](0,576460752303423487)(fits_nil _)eq_refl)as(n7 & E7 & Rg7).
apply(Back _ _ F7).
pose proof(kept_trans _ _ _ _ P6 P7)as K_;clear P7;rename K_ into P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "extend_memory_cost1") _ _ r Ar8 Ms S7 B7 R7 Rt)
as(u8 & l8 & v8 & S8 & M8 & B8 & P8 & L8 & R8 & F8 & N8).
apply(Back _ _ F8).
pose proof(kept_trans _ _ _ _ P7 P8)as K_;clear P8;rename K_ into P8.
assert(Ar9:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "access_gas_cost") _ _ r Ar9 Ms S8 B8 R8 Rt)
as(u9 & l9 & v9 & S9 & M9 & B9 & P9 & L9 & R9 & F9 & N9).
destruct(N9[](100,3000)(fits_nil _)eq_refl)as(c9 & E9 & Rg9);subst v9.
apply(Back _ _ F9).
pose proof(kept_trans _ _ _ _ P8 P9)as K_;clear P9;rename K_ into P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(reader_returned _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "add_sat") _ _ r Ar10 Ms S9 B9 R9 Rt)
as(u10 & l10 & v10 & S10 & M10 & B10 & P10 & L10 & R10 & F10 & N10).
assert(Fit10:fits[(strlit "acc",(100,3000));(strlit "w",(0,576460752303423487))]u9).
{ intros x i Q;cbn[look]in Q;destruct(bool_decide _)eqn:Qa in Q.
- injection Q as <-;apply bool_decide_spec in Qa;subst x;exists c9;split;[|exact Rg9].
unfold has_word;rewrite L9,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
- destruct(bool_decide _)eqn:Qw in Q;[|discriminate Q].
injection Q as <-;apply bool_decide_spec in Qw;subst x;exists n7;split;[|exact Rg7].
unfold has_word;rewrite L9,L8,L7;repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|?];[first[rewrite E7;reflexivity|exfalso;revert Eq;vm_compute;discriminate]|]).
exfalso;lazymatch goal with N:?k<>?k|-_=>exact(N eq_refl) end. }
pose proof(N10 _ (200,18446744073709551615)Fit10 cost_range)as(n10 & E10 & Rg10).
apply(Back _ _ F10).
pose proof(kept_trans _ _ _ _ P9 P10)as K_;clear P10;rename K_ into P10.
exists u10,l10,c9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
split;[|exists n10;split;[unfold has_word;rewrite L10,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[rewrite E10;reflexivity|exfalso;exact(No eq_refl)]|
destruct Rg10 as(Rg10 & _);cbn[fst]in Rg10;lia]].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.

Theorem charge_returned input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->returned r ->lower<=clock t ->len_aligned h ev ->
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\guest_arenas u /\
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u /\
(spendable u ev+100<=spendable h ev /\metered_stack h u ev rec) /\has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Bh U P Run0 Rt Low Al;assert(Good:finish_or_error r)by(destruct r as[[]|];cbn in *;tauto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Mh:metered_stack h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
destruct(bindings_returned h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Bh Run0 Rt)
as(u3 & l3 & c & S3 & M3 & B3 & Ptr3 & A3 & (C3 & amt & Amt & Pos) & R3 & F3).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
pose proof(metered_fields h h u3 ev rec Mh(proj1(proj1 I3))(kept_meter _ _ _ Ptr3))as G3.
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exfalso;destruct o as[| | | |v0|? ?|?];try destruct Rt;exact(charge_never_returns _ _ _ _ E). }
pose proof(metered_chain h u3 u4 ev rec G3(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
destruct(stack_copy_field u3 u4 h ev rec copy_charge 2 None msg ev 112(or_introl(conj eq_refl eq_refl))Cc M3 Fr Gap I3 E Logic.I(Ptr3 112 ltac:(tauto)))as(I4 & _).
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(light_copy_warm u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
pose proof(metered_fields h u4 u5 ev rec G4(proj1(proj1 I5))(fun i I=>High5 i ltac:(lia)))as G5.
pose proof(charge_call_exact(panLang.Var Local(strlit "cost"))amt u3 u4 ev M3 Fr(proj1(proj1(proj1(proj1 I3))))Amt E)as Exact.
assert(Drop:spendable u5 ev+100<=spendable h ev).
{ rewrite(spendable_fields u4 u5 ev(High5 64 ltac:(lia))(High5 192 ltac:(lia)));pose proof(proj2 G3);lia. }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(conj Drop G5)(conj A5(conj R5 F3))))))).
Qed.

Theorem lookup_returned input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->
storage_key_order bs tx ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->returned r ->lower<=clock t ->len_aligned h ev ->
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h copy_after_code u /\mapped u /\qbb h ev rec u /\spendable u ev+100<=spendable h ev /\len_aligned u ev /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start fb Root Order Bh Sponge U P Run Rt Low Al;assert(Good:finish_or_error r)by(destruct r as[[]|];cbn in *;tauto).
pose proof Bh as(N & _).
destruct N as(Fr & Gap).
destruct(charge_returned input ctxt s0 k copy_after_warm h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D Root Bh U P Run Rt Low Al)as(Warm & x & last & a1 & b1 & S & M & Ba & Bx & (Dropx & Ptrx) & Addr & Rx & F).
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(copy_expand_light start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ev 112(or_introl(conj eq_refl eq_refl))
C Hit M Bx (proj2(proj1(proj2 Bx))) Ba Ent Eval)as(By & Bfy & Bay & _).
pose proof(light_bal_inv_frame h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(light_bal_inv_frame h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & Ien & _ & (RMen & Cache & Idx) & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(reached_trans _ _ _ _ _ _ Root In)as HitCode.
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia) Sponge Fr Gap Ien RMen Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as(Iz & _).
pose proof(light_ext_high input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia) Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply Cells.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Gu:metered_stack x u ev rec).
{ set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start x ev rec Ms Fr Gap dx y amount rv Inside M(conj(proj1 Ptrx)(N.le_refl _))
(proj1(proj1(proj1(proj2 Bx))))(proj2(proj1(proj2 Bx)))Ba Arg Small Eval)as Gy.
pose proof(metered_data x y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields x u5 u ev rec G5 (proj1(proj1 (qbb_frame h z u ev rec eq_refl Iz))) _).
intros i I;unfold gas_cell;apply Cells.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)
(conj(qbb_frame h z u ev rec eq_refl Iz)(conj(N.le_trans _ _ _ (proj1 (N.add_le_mono_r _ _ 100) (proj2 Gu)) Dropx)(conj(proj2(proj1 Gu))(conj Tail(eq_trans F Ft))))))).
Qed.

Import Qal3.
Theorem extcopy_body_amount input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->frame_record ev ->w2n rec+104<=w2n ev ->copy_ready s ->
account_head s ev rec ->len_aligned s ev ->
forall z rv,evaluate(dispatcher,dispatch_entry s(n2w 60))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable s ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Route:exists cost,dispatch_route(n2w 60)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_extcodecopy"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(strlit "op_extcodecopy")=Some([],(function_body guestFn_op_extcodecopy,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body _ _ s t _ _ _ Route Fn (reached_root _ _) Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 60))))in *.
assert(E:state_frame h=state_frame s)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k s D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;reflexivity. }
intros z rv Disp;refine(nullary_dispatch_amount s z _ _ _ rv ev Route Fn M _ Disp);intros v y Body.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)).
change(spendable y ev+100<=spendable h ev).
destruct(lookup_returned input ctxt s0 k h y _ lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Order Bh Floor U P Body Logic.I Time Al)as(Warm & Code & x & last & Visit & Mx & Ix & Dx & Lx & Tail & Frame).
assert(Q:qbb x ev rec x)by(destruct Ix as((Sx & _) & Bx);exact(conj(conj Sx(fun _ _=>eq_refl))Bx)).
pose proof(copy_tail_metered x last x ev rec _ Mx Fr Gap Q(conj(conj(proj1(proj1 Ix))Lx)(N.le_refl _))
(copy_ready_span s ev rec M Fr Gap St Pb Ready h E (seen_journal_cells h ev (proj1 Mh) Warm Code) x Visit)
Tail Logic.I)as(_ & Le).
change(spendable(state_frame y)ev+100<=spendable h ev);rewrite Frame;change(spendable last ev+100<=spendable h ev);lia.
Qed.
End QcIL.

Module Qb69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qss QkG QE1 Q0P QD0 QgR Qbb3 Qxx QiE Qdo QTp QaU Qec Qfs Qbf QbM QbL Qaq Qc5 Qaj QbS QbB QQ QJi QCm QcW QbO QaO Qxv QyC QJ Qv4 Q2p QRZ QN QG QaF QbD QhV QuL Qax.
Import SourceSemantics.
Import QiW QPs QPz QNT Qdk Qfb QYb QIa Qagh Qav8 QbnR.
Import QnJ QXu Qa66 QeI Qsx.
Import QaKF QbjP QD0 Qbb6 QCQ QrB QQo QaPV Qbaq QbfE QgR QkY Qrp Qro QrG QRZ.
Import Qb5 QaW QbO Qc7 QhE QaG QhP QaS Qac.
Import QiH Qaw Qcm Qbk Qah QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qf2 Qao Qan Qbg Qa7 Qa4 QhH Qe5.
Import QdV Qir Qee QaU Qjf QaO QaF QbC Qag.
Import Qii QiR Qhp.

Import QDW QD1 QDn QE7 Qm9 QcX QET Qj7.

Import Qrm QahB.
Import QrQ Q0N QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 QcW Qjy QEw QFz.
Import Qqi Qij Qdy Qai QeE Qb4 QG Qav QbB Qak QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB Qagm QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagm Qpz QKV.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP QaK Qco QaS QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb.

Import Qk4 QaU Qea Qaq Qmk Qbf QiO QaB QDJ QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu.
Import Qks.
Import QbX Qck Qb4.
Import Qtw.
Import QcU QKj Qc2 QeX QHJ.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qob.


Import Q89.
Import QMf Qabf.
Import Qabx Qwu.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qct Qaby Qk1 QbE.
Import Qadw.
Import QadN Qadx Qpz Qa4 Qbt.
Import QVE QyS Q6R QgK Qakq.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import QBT Qagl Qro Q7D Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI Qjg.
Import QEH QPv QAb.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Ast HostMemory.
Import Qa4M Qbh3 QaLm QhB QvX QhV.
Import QpU QaKK Qa0K Qa0L QaRS Qa51 Qa52 Qa53 Qa17 Qahn Qa54 Qa18 QaX1 QaSX QaAR QaLq Qa55 Qa56 Qaz0 QSs QaE7 QaNr Qjm QxY QF6 QaVD Qke QcB QY QT QaW Qnp Qap QaU QZ Qip QaK Qct Qcx Qa4 QqJ QaL QQ Qa7 QcW Qab Qai Qan QJ QaY Qac QbE QiZ Qaa QN Qam Qhr Qa9.
Import QaYf Qts QawN Qpf QiE Qak QG.
Import panSem.
Import Qsv QkT.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import alignment.
Import SourceSemantics.
Import QpU Qaq Qpf QgV QcZ QzU Q0T QEz.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.

Import QWU.

Import QU.
Import Qas.
Import QG QN QaS QJ.
Import Qbf.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.

Import QFd.
Import Qss BBPc Q6G QKp QrG QMB Q0b QKf QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo.
Import QPs QPz QNT.
Import Qte QaC Qec Q0P Qa66 QIa Qro Q7D Qrp QbdO Q6W Qaq5 Qap8 Qaq6 QbnS.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo Qaq5.
Import Qec QPs QPz QNT.

Import Qbp QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qke Qazm QalJ QfH QsQ Qb5 Qalc Qlb Qvk QaoX Qa4Q QeM Qmg QbD Qbge.
Import QaAo Qa1V QJf QU QiN QZ QbC QVk Q6S Q6w Qa5Q Qbt QaN QgK.
Import QdT QbE Qya Qar6.
Import QE3 Qbb QSZ QaUO Qag Q0T.
Import Qvm QVl QEz.
Import Qik QfL Qav QaV Qcl QcK Qwu Qcd Qbr Qa4q Qdc Qa4p.
Import QRv QaIK QaTP QaSU Qij QaTO Qa1S QaTN QaFM QaDk Qah QL1 QMJ Qazj QaxS Qaso Qts Q7W Qeg Qaf QcC Q0L.
Import QaY Q8Q.
Import QkH QVH QaRP QaCL Qde Qac Qa9 Qan.
Import QcA Qam.
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS Qap QkY Qmd QaXX Qja Qa4 Qql QqJ QcZ QcW QbO QE9 QmR Qaa Qqc QhV Qt4 Qae.
Import QaEs QBi Qvo QAe Qsc QQo QaH Qbv Qaz QaE Qa7.
Import QmG QaoZ Qs8 BBCopy QgR QAK QA7 QaJv QiE Qdo QaU Qfs Qbf QbM Qaq Qc5 Qaj QaK Qct Qak QaP QeE QSk Qax1 QvX QaTd QaYj QaPg QaTc Qavj Qb4 QbB QQ QaS QiO Qab Qai QaO QJ Qol QN QaG2 Qwi QG QaF QvH QKf QqT Qax.
Import QnY Qbcq QafA Qaq0 Qbcr QY Qpf.
Import HostMemory.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68.
Import QbmT QbfF Qbp6 QPb.
Import QGi QBL.
Import Q6p Qah2 Qpo Qap8 Qavn QaAz Qbw7.
Import Qaq5 QaxK Qaq6 QazI QTp Q2p QbS Qdm Qi0 QrS Qv4 QjF Qku QasP Q0P QaAA.
Import QdG QaF QaO QN2 Qase QaAB Qand QbTm QbTn QarA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcIJ Qal3 QcIK QcIL Qaq6 QaiA QajN.
Definition read_rule start lower byte := forall head x y j pc b,ready_round start lower byte head x y j pc b -> charged_call start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In byte packet_writers ->byte<>253 ->dispatch_ready byte precondition start lower ->
(forall a en u (b:word 8) ev rec,state_frame en=state_frame a ->reached QG.entry_call start frame_dispatch_call en ->
w2n b=byte ->eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->executing_stack_state en ev rec ->placed_frame_buffer a ev ->placed_frame_buffer en ev ->
frame_record ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->len_aligned en ev ->copy_ready en ->
bank_words en u ev rec /\
forall z rv,evaluate(dispatcher,dispatch_entry en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev) ->
read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b (At & Past & On & Run & Next & Time & Bank & Meter & W & NC & Byte & Pc & Fetch & NE & NS).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Loop.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Al:forall ev rec,executing_stack_state x ev rec ->len_aligned en ev).
{ intros ev rec ((Ev & _) & _);destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _).
unfold active_child in Ev,A;rewrite Ev in A;injection A as <-;exact L. }
pose proof(proj1(meter_ranges x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,executing_stack_state x ev rec ->placed_frame_buffer x ev).
{ intros ev rec ((Ev & _) & _);destruct Bank as(a & r & tl & root & st & Lv & _ & _ & _ & _ & B & _).
pose proof(proj1(proj1 Lv))as E;unfold active_child in *;rewrite E in Ev;injection Ev as <-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start frame_dispatch_call en ->evaluate(frame_dispatch_call,en)=(None,u) ->
clock y<=clock u ->executing_stack_state x ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words en u ev rec /\
forall z rv,evaluate(dispatcher,dispatch_entry en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(range_ready_fields input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next
ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(executing_stack_data x en ev rec eq_refl Live)
(executing_stack_data x en ev rec eq_refl Live)(buffer_data_transfer x en ev eq_refl(Buf ev rec Live))
(buffer_data_transfer x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }

intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_account_debits input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->extended_lookup_core [60;59] start lower ->
read_rule start lower 49 /\read_rule start lower 63 /\read_rule start lower 59.
Proof.
intros D start U P Warm Core.
assert(Go:forall op,(op=ReadBalance \/op=ReadHash) ->forall byte,(byte=49 \/byte=63) ->List.In byte packet_writers ->
n2w byte=account_opcode op ->read_rule start lower byte).
{ intros op Which byte Acc In Code.
refine(range_ready_debit input ctxt s0 k lower byte account_head D In ltac:(lia)
(account_dispatch_ready _ _ _ Warm(lookup_account_part _ _ _ Core)Acc)_).
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in *;rewrite Byte,Code in *.
pose proof(account_head_frame a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(light_account_metered op input ctxt s0 k lower en u ev rec D U P Site Which Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(account_body_amount op input ctxt s0 k lower en u ev rec z rv D U P Site Which Fetch Run Low Se Pe Fr Gap He Al Disp). }
split;[apply(Go ReadBalance);first[reflexivity|now left|now right|cbn;tauto]|
split;[apply(Go ReadHash);first[reflexivity|now left|now right|cbn;tauto]|]].
refine(range_ready_debit input ctxt s0 k lower 59 account_head D _ ltac:(lia)
(extended_dispatch_ready [60;59] _ _ 59 Warm Core(or_intror(or_introl eq_refl)))_);[unfold packet_writers;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in *;rewrite Byte in *.
pose proof(account_head_frame a en ev rec Frame Sa Pa Fr Gap Head)as He.
split.
- exact(proj1(light_size_metered input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap He Al)).
- intros z rv Disp;exact(size_body_amount input ctxt s0 k lower en u ev rec z rv D U P Site Fetch Run Low Se Pe Fr Gap He Al Disp).
Qed.

Theorem range_extcopy_debit input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
bb_aw_head start lower ->extended_lookup_core [60;59] start lower ->read_rule start lower 60.
Proof.
intros D start U P Warm Core.
refine(range_ready_debit input ctxt s0 k lower 60 account_head D _ _
(extended_dispatch_ready [60;59] _ _ 60 Warm Core(or_introl eq_refl))_);[unfold packet_writers;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al Ready.
unfold w2w in *;rewrite Byte in *.
split.
- exact(proj1(light_extcopy_metered input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready
(account_head_frame a en ev rec Frame Sa Pa Fr Gap Head)Al)).
- exact(extcopy_body_amount input ctxt s0 k lower en u ev rec D U P Site Fetch Run Low Se Pe Fr Gap Ready
(account_head_frame a en ev rec Frame Sa Pa Fr Gap Head)Al).
Qed.

Theorem read_round input ctxt s0 k cut (x y:S) n j pc (b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
drop_premises start cut ->reached QG.entry_call start frame_loop x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut+1<clock y ->
banked_buffer_head start x ->metered_head x ->gas_potential x n ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
List.In (w2n b) [49;63;59;60] ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(exists m,gas_potential y m /\m+100<=n) \/QbqU.cold y.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
destruct(reached_frame_prefix start x(proj1 M)At)as(head & Top & Past).
refine(charged_or_stopped input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In] in In;lia. }
destruct(classic(early_dispatch_exit(dec_clock x)b \/short_stack_at(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Case':early_dispatch_exit en b \/short_stack_at en b)by exact Short.
destruct(short_metered_dispatch en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(excluded_never en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In] in In |- *;tauto. }
pose proof Light as(_ & _ & _ & _ & _ & _ & Core).
destruct(range_account_debits input ctxt s0 k(cut+1)D U P Warm Core)as(Bal & Hash & Size).
pose proof(range_extcopy_debit input ctxt s0 k(cut+1)D U P Warm Core)as Copy.
cbn[List.In] in In;destruct In as[H|[H|[H|[H|[]]]]].
- refine(Bal head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Hash head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Size head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
- refine(Copy head x y j pc b _).
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qb69.

Module QbJt.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qal4 QbqU QbZW Qb68 QRZ.
Import Qbxr Qcgx.
Import QbBa Qcr4.
Import Qb69.
Definition read_split root (start:S) rate cheap:=forall s t k,reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In (w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60] /\~cleanup_step s t k /\open_round s t b j /\k<=139+j) \/cleanup_step s t k).


Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
funded_premises (set_clock(k+3)s0) 1 ->spill_transitions QG.entry_call start ->
read_split QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
rated_split QG.entry_call start rate (dear*32) ->
(forall s t j,reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->cleanup_step s t j ->j+rate*room t<=dear*32+rate*room s) ->
ledger_rounds QG.entry_call start call_bank cheap dear rate.
Proof.
intros D start Prem Pay Split Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(potential_determined s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(more_tick 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply more_start).
assert(Run':evaluate(frame_iteration,dec_clock x)=(None,y))by(rewrite Dx;apply more_run;[exact Run|discriminate]).
assert(On:enters_loop frame_guard x=true)by(apply more_enters;[exact Act|lia]).
assert(On':enters_loop frame_guard y=true)by(apply more_enters;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)frame_loop x)by(rewrite Up;exact(reached_more 3 _ _ _ _ At)).
destruct(reached_frame_prefix _ _ (proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(funded_premises_suffice _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(frames_data s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(frames_data y t i eq_refl eq_refl)).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j2 & W2).
destruct(classic(cleanup_step(dec_clock x)y j2))as[Clean|NC2].
{ destruct(ended_frames input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(frames_determined x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(full_bank _ _ _ Pm (Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap (raised_cleanup 3 (dec_clock s)t j j2 (proj1 M) Run W Clean)). }
assert(NC:~cleanup_step(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(raised_cleanup_up 3 (dec_clock s) t (dec_clock x) j j2 (proj1 M) Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(runnable_or_cleanup _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(runnable_bit s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:guest_arenas x).
{ destruct Drops as(_ & U & P & _).
exact(consumer_arenas (set_clock(k+3)s0) x frame_loop (1+1) Mu(Qav.declaration_base _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc (b:word 8),eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,more_eval;exact Pc|].
rewrite Dx;change(frame_call_state(before_selection(more 3(dec_clock s)))pc)with(more 3(frame_call_state(before_selection(dec_clock s))pc));rewrite more_eval;exact Fetch. }
pose proof(premised_level input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',call_bank t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm (Back _ (stayed_frames _ x y l Bank Stay Fx)))|lia].
- pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',call_bank t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/p'+98<=c+64*N.of_nat l+32 \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[first [solve[right;symmetry in H;auto 10]|left;cbn[List.In];tauto]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(fetched_byte_agrees(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Kill|[In2|[Which|Which]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(read_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;lia].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(stopped_round (dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;first[ left;lia |right;split;[lia|exact Mid]]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror Off) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold opening_bytes in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm3 (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;first[ left;lia |right;split;[lia|exact Mid]]].
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;first[ left;lia |right;split;[lia|exact Mid]]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;first[ left;lia |right;split;[lia|exact Mid]]].
+ apply Cheap.
assert(Poor':poor_frame(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(aligned_stack_data x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;first[ left;lia |right;split;[lia|exact Mid]]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;first[ left;lia |right;split;[lia|exact Mid]]].
+ exists(m+64*N.of_nat l+0);split;[|right;first[ left;lia |right;split;[lia|exact Mid]]].
exists m,l,0;refine(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror _) eq_refl)))).
exact(Off:cold t).
Qed.
End QbJt.

Module QaIp.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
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
Import Qa8 QGE QT Qat QU QZ Qau Qaq QaB QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import Qe6 Qac QbQ.
Import Qc5 QLm Qa0.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45 Qau0.
Import QU QaB Qc5 Qe6 QLm Qa0 Qaq7 QaK5 QXQ.
Import Qat1 QaLM QaJK Qaxm.
Import Qavo.
Import Qawa Qawb Qajp QanB.
Import QaQv QaPB Qapj QaLO.
Import QaFm QaQw QaQx.
Import Qavq.
Open Scope N_scope.
Local Opaque walk known upper_map sharp_loops.
Import QaA1 QaEQ QasC.
Import QawA QaM1 QaOE.

Import QaJL Qfs QxF QaGE.


Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,
reached QG.entry_call (set_clock k s0) frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->cleanup_step s t j ->
j+rate*room t<=price+rate*room s).
End QaIp.

Module QaVd.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qo0 QG QT Qax QS9 Qxl QE5 QzH QKQ.
Import string.
Import mlstring.
Import finite_map.
Import QGQ QwY Qb3 QEJ QtO QWx QJw QN QHX.
Import QrV Qr3 QHY QuY QAX QXD QRY QSn QzD.
Import Qpc QYH Qyj QZw Q0h QJA QPy Qao QgF QZC.
Import Q0I QOz QIO.
Import words.
Import QpO QrM QY QcG QaF QdG QJ QbB QfG Qtz QiW QeQ QMc QKR.
Import Qdm Q0i QeS QasP Qf4 Qxo QIj QtU Qoc QbD Qacp QbM.
Import QaS QaO QgT QN2 QQ Qbf QaDD.
Import QcfL QxF QvP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
 
Import QaRp.
Import QbD.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->gas_potential s n ->P s p ->has_heap s ->
evaluate(frame_iteration,dec_clock s)=(None,u) ->driver_active u ->
source_work statement_steps frame_iteration (dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/(p'+98<=p /\exists m,gas_potential u m /\m+98<=n) \/(p'+32<=p /\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:spill_transitions root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:returns_paid rate root start frame_iteration terminal.
Hypothesis Done:forall s t,reached root start frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration ((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n) by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,gas_potential s n ->P s p ->has_heap s ->reached root start frame_loop s ->mapped s ->
evaluate(frame_loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps frame_loop s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(potential_positive s n Pot) as Positive.
assert(Idle:forall x h,~driver_active x ->has_heap x ->evaluate(frame_loop,x)=(r,t) ->source_work statement_steps frame_loop x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(idle_loop x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate (Some Error) t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(driver_active s)) as [On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as (v & G & NZ).
unfold frame_loop in E,W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta [ValWord] in E,W.
destruct(bool_decide(v=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn [negb andb] in E,W.
destruct(clock s=?0) eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn [negb andb] in W;destruct(evaluate(frame_iteration,dec_clock s)) as [res u] eqn:B.
assert(nt:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps frame_iteration (dec_clock s)) as [j J].
assert(Inside:reached root start frame_iteration (dec_clock s)) by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear (dec_clock s) Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-source_work_unfold,J in W;change(statement_steps(While frame_guard frame_iteration)) with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n) by(rewrite <-(N.mul_1_r (4+cheap)) at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s) by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work statement_steps frame_loop u=Some h ->evaluate(frame_loop,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None) as -> by(destruct Way as [->| ->];[reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)]).
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(mapped_preserved _ _ _ _ B M) as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(driver_active u)) as [Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active) as (m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J) as (p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s -> 4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m (dear*p') (dear*p) j (rate*room s) (rate*room u) (owed rate r t) h terminal Less A Sum). }
destruct Pay as[(Le & K)|[(Le & m' & Pm' & Dm)|(Le & K)]].
+ apply Step;assert(dear*(p')<=dear*(p)) by(apply N.mul_le_mono_l;lia);lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done (dec_clock s) u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(potential_determined u _ _ Pm Pm')as <-.
pose proof(N.mul_le_mono_l _ _ (4+cheap) Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+ apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(source_work_total statement_steps frame_loop u) as [h H].
destruct res as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve[apply same_some in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)];
change(While frame_guard frame_iteration) with frame_loop in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k) in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n p,gas_potential s n /\n<=cap /\P s p /\p<=tokens) ->
returns_paid rate root start (function_body guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap) by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens)) by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s (strlit "go") One (panLang.Const(n2w 1)) _ (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) _ eq_refl _).
refine(seq_at rate _ frame_loop _ _ 2 _ (fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) x) by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i (potential_memory s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp) Heap
(reached_child _ _ _ _ _ _ Rx (seq_left_run frame_loop _ x)) M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End QaVd.

Module QbZX.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qo0 QG QT Qax QS9 Qxl QE5 QzH QKQ.
Import string.
Import mlstring.
Import finite_map.
Import QGQ QwY Qb3 QEJ QtO QWx QJw QN QHX.
Import QrV Qr3 QHY QuY QAX QXD QRY QSn QzD.
Import Qpc QYH Qyj QZw Q0h QJA QPy Qao QgF QZC.
Import Q0I QOz QIO.
Import words.
Import QpO QrM QY QcG QaF QdG QJ QbB QfG Qtz QiW QeQ QMc QKR.
Import Qdm Q0i QeS QasP Qf4 Qxo QIj QtU Qoc QbD Qacp QbM.
Import QaS QaO QgT QN2 QQ Qbf QaDD.
Import QcfL QxF QvP.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
 
Import QaRp.
Import QbD.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->gas_potential s n ->P s p ->has_heap s ->
evaluate(frame_iteration,dec_clock s)=(None,u) ->driver_active u ->
source_work statement_steps frame_iteration (dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/((p'+98<=p /\exists m,gas_potential u m /\m+98<=n) \/ (p'+5<=p /\k+rate*room u<=dear*5+rate*room s)) \/(p'+32<=p /\k+rate*room u<=dear*32+rate*room s)).

Hypothesis Steps:spill_transitions root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:returns_paid rate root start frame_iteration terminal.
Hypothesis Done:forall s t,reached root start frame_iteration s ->
evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration ((cheap+dear)*98).
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n) by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,gas_potential s n ->P s p ->has_heap s ->reached root start frame_loop s ->mapped s ->
evaluate(frame_loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps frame_loop s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t).
Proof using Steps Rounds Dear Done.
intro n;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(potential_positive s n Pot) as Positive.
assert(Idle:forall x h,~driver_active x ->has_heap x ->evaluate(frame_loop,x)=(r,t) ->source_work statement_steps frame_loop x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(idle_loop x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate (Some Error) t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(driver_active s)) as [On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as (v & G & NZ).
unfold frame_loop in E,W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta [ValWord] in E,W.
destruct(bool_decide(v=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn [negb andb] in E,W.
destruct(clock s=?0) eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn [negb andb] in W;destruct(evaluate(frame_iteration,dec_clock s)) as [res u] eqn:B.
assert(nt:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps frame_iteration (dec_clock s)) as [j J].
assert(Inside:reached root start frame_iteration (dec_clock s)) by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear (dec_clock s) Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-source_work_unfold,J in W;change(statement_steps(While frame_guard frame_iteration)) with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n) by(rewrite <-(N.mul_1_r (4+cheap)) at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s) by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work statement_steps frame_loop u=Some h ->evaluate(frame_loop,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None) as -> by(destruct Way as [->| ->];[reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)]).
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(mapped_preserved _ _ _ _ B M) as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(driver_active u)) as [Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active) as (m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J) as (p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
assert(Step:j+dear*p'+rate*room u<=cheap+dear*p+rate*room s -> 4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*p+rate*room s).
{ intro A;exact(ledger_step n m (dear*p') (dear*p) j (rate*room s) (rate*room u) (owed rate r t) h terminal Less A Sum). }
destruct Pay as[(Le & K)|[[(Le & m' & Pm' & Dm)|(Le & K)]|(Le & K)]].
+ apply Step;assert(dear*(p')<=dear*(p)) by(apply N.mul_le_mono_l;lia);lia.
+ pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound.
pose proof(proj1(Done (dec_clock s) u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=(cheap+dear)*98+rate*room s)in Charged.
pose proof(potential_determined u _ _ Pm Pm')as <-.
pose proof(N.mul_le_mono_l _ _ (4+cheap) Dm)as Enough;rewrite N.mul_add_distr_l in Enough;lia.
+ apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
+ apply Step;pose proof(N.mul_le_mono_l _ _ dear Le)as Bound;rewrite N.mul_add_distr_l in Bound;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(source_work_total statement_steps frame_loop u) as [h H].
destruct res as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve[apply same_some in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(frame_iteration_flow _ _ _ B)];
change(While frame_guard frame_iteration) with frame_loop in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k) in W;apply same_some in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n p,gas_potential s n /\n<=cap /\P s p /\p<=tokens) ->
returns_paid rate root start (function_body guestFn_run_frames)(ledger_total cap tokens).
Proof using Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap) by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p)<=dear*(tokens)) by(apply N.mul_le_mono_l;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s (strlit "go") One (panLang.Const(n2w 1)) _ (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) _ eq_refl _).
refine(seq_at rate _ frame_loop _ _ 2 _ (fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) x) by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i (potential_memory s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp) Heap
(reached_child _ _ _ _ _ _ Rx (seq_left_run frame_loop _ x)) M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End QbZX.

Module QdK2.
Import Qdp Qbw QaJ Qb9 Qeb QaD Qam Qei.
Import QcF Qe7 Qfq Qe4 Qgh QcE QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QeN.
Import QeZ Qat Qp5.
Import QjZ QbG Qah Qqk.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Import QdP.
Import Qba QOO QEk Qaf QcP QqB Qcv Qbn Qfx.
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT QbJ Qaz.
Import Qvy Qbd.
Import QsG Q1Q.
Import QaH QI9 QgW.
Import Qbe Qbi.
Import Qko Qaw.
Import QaX Qph QIG.
Import Qd1 QQC QWO.
Import Qsi.
Import Qh3 QbK Qj3 Qs3 Qa2.
Import Qgo Qa3.
Import QDC.
Import QapY.
Import Qb8.
Import QcB Qav QcX QaP Qaqf Qe9 Qcb Qan Qcg QFE Qhr Qfk Qil Qe3 Qff.

Import QJa QaV Qbb Qia Qbr QcM QhY QkS Qhe.
Import QNZ.


Import QaY.
Import Qfp.
Import QeA QfV QfN.
Import QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qfa Qbm QbN QeG Qau Qa1.
Import QbI Qcz Qew Qfc QcI QdX Qbq Qa5 QbR.
Import QcH QdF Qdl Qbc.
Import Qdh.
Import QdA.
Import QdZ Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM.
Import QeH.
Import Qet Qcd Qd2 QdC Qe0 QaE.
Import Qbj Qcq.
Import QzE QbT.
Import Qxc Qbl.

Import Qcm.
Import Qef Qjd.
Import Qbk.
Import QanU QIo QbQ Qeu Qmw.
Import Qqj Qg0.
Import QbD Qq2 QuC.
Import Qkf Qhf QaI Qa6 Qa0 QaM.
Import Qo3 Qrr QmZ QaT Qfn QrD.
Import Qlm Qqe Qr2 Qcc QuK Qk1 Qbs Qez Qem QlU.
Import Qti.
Import Qu7 Qvv QvI Qft Qg8 Qjo QbL QbS.
Import Qu8 Qtn.
Import Qt1 Qw6 Qwd Qvr Qca.
Import QaW QcY Qqw Qkq Qcu Qbg QqE Qvl Qv6 Qeg Qf8 Qc6 Qi7 Qv1.
Import Qyo Qt3 Qy5 Qhb.
Import Qzy QfC.
Import QmQ Qzq Qks.
Import QrT.
Import Qur Qqr.
Import Qzr QmY Qjp.
Import Qp7 QmM.
Import Qxn Qb5 Qre Qxd Qbt.
Import Qwo QIT.
Import QakH QLC.
Import QlK Qak7.
Import QzF Qah7 Qog QacP Qey.

Import Qzg.


Import QLE Q8g.
Import QKZ Qp6 QGg Qhw QML.

Import Qgx.
Import QeL.

Import Qhj.

Import Qou.
Import Qaml.
Import Qao7 Qqf.
Import Qakg.
Import Qak9 QakI Qaik.
Import Qyy QGl.
Import Qcx.

Import Qx6.
Import QM6 QES Qul Qr4 QvU QsV.

Import QI1 QUO QTb Qe2.
Import QNB QhD QVp QWa QOF QTF QVq.
Import QPa QPb.


Import QLu.
Import QWP QVr QW2.
Import QXd QXF.
Import Q48 Q6g.
Import Qajz Qvj.
Import QaQ QIq Qqo Qlr Qg5 Qht.
Import QaoD.
Import Qaaw QqI Qapq QapL.
Import QJn Qtp.
Import QH1 QSA.
Import QaB QaG QbP QfZ Qdg QcD.
Import Qjc Qf1.
Import Qgd QfE.
Import QjC Qj9 Qka.
Import QjE Qg4 Qib.
Import QhO.
Import Qg3.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qkg.
Import QiK QjN.
Import Qkh Qki.
Import QjS.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qll QmO QkP Qj1.
Import Qrb QjB Qqh Qi8 Qod QiS.


Import Qt7.
Import Qpq Qww QbV.

Import QwK QwL.
Import QwQ Qwq QbU.
Import Qwl.
Import QamN.
Import Qapo Qns Qnq QmV.
Import Qrv.
Import QrZ QapX.

Import QFu QGw Qye.

Import QapZ Qapr QNi.
Import QPl Qap2.
Import Q4b.

Import QakJ Qanh.
Import Qaj1 Qajg Qacu.

Import Quy Qpi Qes.
Import Qq5 Qw0 Qcy.
Import QAn QU9 QTX.

Import Qarb.

Import Qamz QIu.

Import Qd3.
Import Qsh Qard Q8Q.

Import QeU QkU QgP.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qda Qgb Qj6.

Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qci Qld QjD Qjh.

Import Qer QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie Qit Qkr.
Import Qjl Qjs.
Import QhL.
Import QgY Qoi.
Import QbH Qbo.

Import Qnd Ql4 QnQ.

Import Qrs QGp Qgg QuT Qn2.
Import QmK.
Import QBm Qjr.
Import QgU.
Import Qly.

Import Qdj Qhx.
Import QkD QgB Qcs.
Import QGc QoE Qhz.
Import QGF Qgu.


Import QH6.
Import QDu QfG.
Import QuX QGX.
Import QTB.
Import QS3 Qfj.

Import Q4t Qgy Qi1 QTv Qha QsS Qkl QuZ Q1W.
Import Qj2 Qji Q4I QjP Q5i.
Import Q3m QFy Q39 Qsk Q2G QMl QHO QSI QSY Q3r Qpu QqK Q4N Qrc QD7 Q4s Q0Z QEX QBD QrC QGj Q49 QIk QpA Q4O.
Import QPB QTu QGf QCa Qsz QCP.
Import QtT Q22.
Import QMx Q23.
Import QU1 QYQ.
Import QiZ Qip Qqb Ql3.
Import QGh Qdm Qo6 Qwk Qw9.
Import QzT.
Import QCW Qej QdN Qnx.
Import Qc7 QhE QhP Qec.
Import QiH.
Import QeP Qjf Qee Qfd.
Import QeB Qim Qiw QiD.
Import Qf2 QhH Qe5.
Import Qir.
Import Qii QiR Qhp.
Import Qk4 Qj7.
Import QIF QKi.

Import Qr0 QMS QNb.
Import QKs QNg QKl QnN QuQ Qv7.
Import QqU Qku QjF QrS Qfg.
Import QHs Qnl Qmu Qwm Q00 QAM.
Import Qq8 QSU QIg Qw3 Qlj.
Import QI7 QOi.
Import QNA QAv QBf.


Import Q9v.


Import Qjy QfH QhB.
Import Qqt Qhl.
Import QJS QHS QiN QWE.
Import QpZ.
Import Qhv QIK Qpz.
Import QdR Qyx QgK QPv.
Import QHy QyS Qic QEH Qrp QBY QAb Qjg.
Import Qij.
Import QDW QD1 QDn QE7 Qm9 QET.
Import Q2M QCV.

Import Qi0.
Import QPY QSc QSy.
Import QapI QB6 Quq.
Import QLj.
Import Qdi.

Import Q0O.
Import Q6w QUf QVk Q5c.
Import QiT.
Import Qadf Q9y Q5b QabI Q3f Qf3 QjT Qa9.

Import Q6S QmR QGx QK3.
Import Qae0 Qag2 Q7E QQI.

Import Q9a QAl Q60 Qna QaaZ Qnz.


Import QmA Qky QeK QhC.
Import QVF QFg.
Import QabJ Q5P.

Import MessageFields Qt8 QGm QqV.
Import Qag3 QXH Qh0 Qp8 Qaf5 Qjn.
Import Qya.
Import Qaca QIA.
Import Qvw.

Import Qok QsI.
Import Qcn Qlu QwF.

Import QHN.
Import Qj4 QEw QFz.
Import Qqi Qdy QeE QdL.
Import QJC.
Import QxP QFF Qm2 QEx QpI.
Import Qacv Q9w.

Import QxJ QkG Quz.
Import Qte.
Import Q4h.
Import Quc.
Import Qady Q7V.
Import QI8 QqP Qadb.
Import Qaea.
Import Qae1 Qqa.
Import Q1J QGU QpK QnL QTo Qo9.
Import QacV Qpm Qev QZr.
Import Qafh.
Import QabK Qacb QMK QacW Q28 QrG.
Import Qmk.
Import QamU QPT QVG QE9 QOq.
Import Qr7 QAS.
Import Qs5.
Import QE1.
Import QUo QMP QDD QpV QiW QED.
Import QQn.

Import QlI QLn.

Import QIJ QGa.
Import Q5q QVE QEm.
Import QWR QMf.
Import Q9S QLv.
Import QzB QMh Qxv.
Import QBT QCm QyC.
Import Qro.

Import QLp.
Import QIW.
Import QamT QJe QQb.

Import Q9P.
Import QadV.



Import QeS Qpk QvL.
Import QPd Qxm.

Import QsT QFA QuN Qd6 QjU Qiy QiJ QFM Qco.
Import Qahk.
Import Qag1 QGI.


Import QFr Qj8.


Import QPk QkI.


Import QqR.

Import QrH QyZ QEM.






Import Qahm.
Import QCk QEy.



Import QDk.
Import Q2w.
Import QkK Q7w QaeM Qaha.
Import Q5Z.



Import QS0 Q51.


Import QpL.

Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QiQ QEj.



Import Qc2.
Import QwC QlY Qne.
Import Qsg.
Import QKI QjA.
Import QeX QoB.
Import QmT Qg1.
Import QGK QjL.



Import Q2F.
Import Q93.


Import Qyn.
Import QaeC.
Import QaeD.
Import QaeR.
Import Qafm.

Import Qmy.
Import QEQ.
Import QUX Qug QqX Qnu.
Import QEv.

Import QMv QpP.
Import QIP QTA QvW Q7R QZQ QvV QvA.


Import QagK QZz.
Import QaoH Q18 Q98 QOW.
Import Q3Y Q2q.

Import QgC QahY QKO.

Import Qrm QahB.
Import QrQ Q0N QhN Qno Q3W Q5z QPe.
Import QaiN QJx Qaia QLT QahG.
Import QeY Qafp Qais.
Import QX8.

Import QahH.



Import Qahl QQv QsZ.
Import Qac9.
Import QLd Qpo.

Import QsH.
Import QaiO QaaS Qlc.
Import Qaib QafI QJi.
Import Qait Qagl Qaji Q4v QG7.
Import QV9 QYy Qagm QajG QKv.
Import Qhm QUW.


Import QaiL Q2L.
Import Qakr.
Import QKV.
Import Qoq Qow QlN Qdk QVn Q3U Q5j Qu9 QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq QoP QhT QBb.
Import QDJ.
Import QDQ Qmt QDo Qrk.

Import QbX Qck.
Import Qtw.
Import QKj QHJ.
Import Qqq QKU.
Import Qe6.
Import Qq0 QAd QdK QeT QyL.
Import QIp QxK QtJ.
Import Qfb Qob.


Import Q89.
Import Qabf.
Import Qabx Q6R Qwu.
Import QabG QabH.
Import Qade Qacw QacU QJp Qaby.
Import Qadw.
Import QadN Qadx.
Import Qakq Q7D.
Import Qabg Qai5.
Import Qaf4 QlC.
Import QXE Qafg.
Import Qjv Qaiq Qajh QIc.
Import QMg Qh8 Qair.
Import Qan4.



Import Qni.
Import Qaip.

Import Qamb QaoS QaoT QaoU.
Import QMN.



Import Qlk Qng QBk QyT Qm1 Qmh.
Import QD6 Qli QtE QqZ Qrz Qvi.
Import QvQ QrL QrO QgF QdG.






Import QgO QgS.

Import QP6 Qkc QJj Qzo.

Import QP7.
Import QQh QSX QLO QLa.

Import QUn.
Import QSa QI0 QT4.
Import QHe QUQ QTj.

Import QQu.
Import Qqz QeQ QrM.

Import QB3.
Import QpO.


Import QzN QBl Qoc Qtz.
Import QBe QAE.

Import QBM.
Import QDN Qvd QsO.

Import Qof.


Import QrK Qx8.
Import QoU QRQ QFs.
Import QFD QTV.
Import QUA.
Import QVj.
Import QU2 QRF.
Import QVx QTl QQk QtM QFH Qfu.
Import QadM.

Import QaoG.
Import Qi4.
Import Qor QFP.
Import QI5.
Import Q9R Qadv QTm.


Import Qfw Qhq.


Import QkL.
Import QanV QJE.







Import Q97 Qrw.

Import Qaj2 Qam7.

Import QHj.
Import QqM Qm4.

Import QgZ.




Import QlB Qsy.

Import QGo.
Import QCe.
Import QoY.
Import QsL Qagb.

Import QaiE.
Import QsX Qai6 Q3M QQm.
Import QJo QIQ QJv QJB Qtm QFe.
Import QHr.
Import QJk.
Import QJG Qn0 QJy.
Import QKc QiX QB4 QJ6.
Import QHu QBq QCz QKE QKh QJ7 QJP Qh4 QAA.
Import QMH QMI QKT.
Import QM0.
Import QNe QM5 Qlw.

Import QNV QM1 QNO Qjq.
Import Q4u QOr.
Import QQV.
Import Q7e.
Import Q7y Q6N.



Import Q7f.
Import QanR Qaoh QanS QKS QalQ.
Import QNI Qan3.
Import QQ1.
Import QpC Qarm Qaqi Qapn.
Import Qaqy.



Import QcJ Qkd.
Import Qaqh.
Import Qaln.

Import Qhu QarK.
Import Qank Qamp.
Import Qanl QMB.

Import QgH QEs.
Import QnT.
Import QGR.
Import QUl Qrj Qam3 Qaqc QYk Qu0.
Import Qanf QeC.
Import Qarf QahZ.
Import QN5 QOd.
Import Qmz Qwb.
Import QE6.
Import QGS Qwy QgN QKw.


Import QoS Qarp QhK.




Import QSQ.





























Import Q7g Q4U Q2Z Q9u Q3q Q8y QwA.
Import QWN QRU QEC Q20 Q1H Q7h Qacq QYw Qak8.
Import QuJ Qamm QalB QNG Qal8 Q15 QaeG.
Import QahC.
Import QGY.
Import QadX Q2i.









Import QJl Qadr.
Import QamP Qan1.
Import Qke QanT.

Import Qaps QTP.


Import QI3.
Import QaqA QJX.
Import QaqC.
Import Qaqj.
Import QaqT QaqU Qagd.
Import Qarq Qarr QaqB.
Import QarM QarN.
Import Qars Qan5.
Import QarO.
Import Qpb Q65.
Import QarP.
Import Qaqk QmG QB7.
Import QarL.
Import Qast.
Import Qas1 Qar2.
Import Qas2.



Import Qn7.
Import QlF.
Import QhX.
Import Qvx QxS.

Import QF2.
Import QqD.


Import QnS Qih QOL.



Import Qafo.


Import QNX Qar4.

Import QapH.
Import Qak4 QaaR Qaeq Qaaf QgT QJA.



Import Qalb.
Import QJ3.
Import QT6.
Import QUe.








Import QaqN.
Import Qaqv Qal7.

Import Qar1.
Import Qaoi Qam4.
Import Qamn.


Import QaqV.


Import QawG.


Import Q1z.
Import Qbu1.
Import QaNY.
Import Qbho.
Import QaWv.


Import QsP.
Import Qbft Q0L Q7W QL1.

Import QauS QaXT QaFL.


Import Qanj QQo.
Import Q1O QaW2 Qa7.

Import QaoK QaNp.
Import QPq QaEA Qjm Qaf9 Qawt Qakz QaVC Qalc Qtl.
Import Qdo Qct QawN QSk QM3 Qbwe Q0T QEz.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QaS QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel QY Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D QV3.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import Qts.
Import Q1L BBCopy.
Import QdV Qbp QiG QpU Qas QT QU QZ Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import Qk6 QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import QOw QVl.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QWh QWs QM3 Q1O QSk.
Import QOm.
Import QWu.
Import QS7 QVW.
Import QWr QWV QUD QSh QV5 QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.

Import Qas.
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




Import QGN QFS.
Import QuL.
Import Qv9 QOV.
Import QHc QRd.
Import QsK QrB QtH QnJ QSg QBX QgR Qsx Qv4.
Import Qt9 QOS Qdn Qde.
Import QE3 QVN QFI.

Import SourceSemantics Parameters.
Import QtN.
Import QBL.
Import Qss BBPc Q6G Q6W QKp QIa Q0b Qzh QKf QqT Qs8 Q68 QGi.
Import Qbwf QaYj Q6p QaG2.

Import QaiA QaVy QNL QJf Qbw6 Qavn Qap8 Qaq6 QaAy.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QaCy.
Lemma nullary_five {F}(en z:state 64 F)op f p rv ev:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(p,One)) ->mapped en ->
(forall v u,evaluate(p,set_locals FEMPTY(dec_clock(dispatch_entry en op)))=(Some(panSem.Return v),u) ->
spendable u ev+5<=spendable en ev) ->
evaluate(dispatcher,dispatch_entry en op)=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Proof.
intros(cost & R)Fn M Pay Body.
destruct(dispatch_route_sound _ _ _ R(dispatch_entry en op)eq_refl)as(_ & Eq & _);rewrite Eq in Body.
destruct(nullary_leaf_returns f p(dispatch_entry en op)z rv(proj1 M)(nullary_lookup _ _ Fn)Body)as(v & last & E & Mem & _).
pose proof(Pay v last E)as Drop.
unfold spendable,cell_nat,gas_cell in *;rewrite Mem;exact Drop.
Qed.
Theorem self_five input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->len_aligned a ev ->
forall z rv,evaluate(dispatcher,dispatch_entry a(n2w 71))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable a ev.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T Al.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Route:exists cost,dispatch_route(n2w 71)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_selfbalance"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(strlit "op_selfbalance")=Some([],(function_body guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(local_nullary_body _ _ a u _ _ _ Route Fn (reached_root _ _) Fetch M Run)as At.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry a(n2w 71))))in *.
assert(E:state_frame h=state_frame a)by reflexivity.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(I:qbb a ev rec h)by exact(qbb_frame a a h ev rec E(conj(conj St(fun _ _=>eq_refl))Pb)).
assert(Mt:metered_stack a h ev rec)by exact(metered_data a a h ev rec eq_refl(conj(conj St Al)(N.le_refl _))).
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
intros z0 rv0 Disp;refine(nullary_five a z0 _ _ _ rv0 ev Route Fn M _ Disp);intros v0 t Body.
pose proof(Logic.I:returned(Some(panSem.Return v0)))as Flow.
change(evaluate(function_body guestFn_op_selfbalance,h)=(Some(panSem.Return v0),t))in Body.
set(Low2:=fun x:S=>qbb a ev rec x /\len_aligned x ev /\spendable x ev+5<=spendable a ev).
refine(proj2(proj2(fee_body_returned frame_dispatch_call a h t ev cm target _ (fun x=>qbb a ev rec x /\metered_stack a x ev rec)Low2
At Mh Fr Range Ptr Name (fun x Q=>proj1(proj1(proj1(proj1(proj1 Q))))) _ _ _ _ _ (conj I Mt) Body Flow))).
- intros x y Eq(Q & G);exact(conj(qbb_frame a x y ev rec Eq Q)(metered_data a x y ev rec(f_equal(@memory_globals _)Eq)G)).
- intros x y Eq(Q & L & D2);split;[exact(qbb_frame a x y ev rec Eq Q)|].
change(len_aligned(state_frame y)ev /\spendable(state_frame y)ev+5<=spendable a ev);rewrite Eq;exact(conj L D2).
- intros stmt x y o' fuel Meter Check Mx ((Bw & Buf) & G) Phr Fl.
split;[|exact(metered_chain a x y ev rec G(metered_phrase stmt x y ev rec fuel o' Meter Mx Fr Gap(proj1 G)Phr Fl))].
exact(conj(light_checked_stack_keep x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl)
(proj2(buffered_phrase stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros stmt x y o' fuel Meter Check Mx((Bw & Buf) & L & D2)Phr Fl.
pose proof(metered_phrase stmt x y ev rec fuel o' Meter Mx Fr Gap(conj(proj1 Bw)L)Phr Fl)as((_ & Ly) & Le).
split;[|split;[exact Ly|lia]].
exact(conj(light_checked_stack_keep x y a ev rec stmt fuel o' Check Mx Fr Gap Bw Phr Fl)
(proj2(buffered_phrase stmt x y ev rec fuel o' Check Mx Fr(conj(proj1(proj1 Bw))Buf)Phr Fl))).
- intros en z v Site (mid & Fee & Eq) Arg (Q & G) Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1(proj1 I)))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:readable_phase true en tx target).
{ destruct(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Q)))as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(readable_account_light input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root Site) U P Get ltac:(lia) Fr Gap Live target Phase Arg Sp Bound Cap Q)as Qz.
assert(Den:spendable en ev+5<=spendable a ev).
{ assert(Paid:spendable mid ev+5<=spendable h ev).
{ pose proof(charge_call_exact(panLang.Const(n2w 5))(n2w 5)h mid ev Mh Fr(proj1(proj1(proj1(proj1 I))))eq_refl Fee)as X.
change(w2n(n2w 5:word 64))with 5 in X;lia. }
change(spendable(state_frame en)ev+5<=spendable a ev);rewrite Eq;exact Paid. }
assert(Gz:metered_stack en z ev rec).
{ assert(Gn:metered_stack en en ev rec)by exact(conj(proj1 G)(N.le_refl _)).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
apply(metered_fields en en z ev rec Gn(proj1(proj1 Qz))).
intros i Ii;unfold gas_cell.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(readable_account_high input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root Site) Live target Phase Arg Sp ltac:(rewrite Off;lia) ltac:(rewrite Off;lia) U P Get ltac:(lia)). }
exact(conj Qz(conj(proj2(proj1 Gz))(N.le_trans _ _ _ (proj1(N.add_le_mono_r _ _ 5) (proj2 Gz)) Den))).
Qed.
End QdK2.

Module Qc6g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qss QkG QE1 Q0P QD0 QgR Qbb3 Qxx QiE Qdo QTp QaU Qec Qfs Qbf QbM QbL Qaq Qc5 Qaj QbS QbB QQ QJi QCm QcW QbO QaO Qxv QyC QJ Qv4 Q2p QRZ QN QG QaF QbD QhV QuL Qax.
Import SourceSemantics.
Import QiW QPs QPz QNT Qdk Qfb QYb QIa Qagh Qav8 QbnR.
Import QnJ QXu Qa66 QeI Qsx.
Import QaKF QbjP QD0 Qbb6 QCQ QrB QQo QaPV Qbaq QbfE QgR QkY Qrp Qro QrG QRZ.
Import Qb5 QaW QbO Qc7 QhE QaG QhP QaS Qac.
Import QiH Qaw Qcm Qbk Qah QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qf2 Qao Qan Qbg Qa7 Qa4 QhH Qe5.
Import QdV Qir Qee QaU Qjf QaO QaF QbC Qag.
Import Qii QiR Qhp.

Import QDW QD1 QDn QE7 Qm9 QcX QET Qj7.

Import Qrm QahB.
Import QrQ Q0N QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 QcW Qjy QEw QFz.
Import Qqi Qij Qdy Qai QeE Qb4 QG Qav QbB Qak QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB Qagm QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagm Qpz QKV.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP QaK Qco QaS QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb.

Import Qk4 QaU Qea Qaq Qmk Qbf QiO QaB QDJ QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu.
Import Qks.
Import QbX Qck Qb4.
Import Qtw.
Import QcU QKj Qc2 QeX QHJ.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qob.


Import Q89.
Import QMf Qabf.
Import Qabx Qwu.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qct Qaby Qk1 QbE.
Import Qadw.
Import QadN Qadx Qpz Qa4 Qbt.
Import QVE QyS Q6R QgK Qakq.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import QBT Qagl Qro Q7D Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI Qjg.
Import QEH QPv QAb.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Ast HostMemory.
Import Qa4M Qbh3 QaLm QhB QvX QhV.
Import QpU QaKK Qa0K Qa0L QaRS Qa51 Qa52 Qa53 Qa17 Qahn Qa54 Qa18 QaX1 QaSX QaAR QaLq Qa55 Qa56 Qaz0 QSs QaE7 QaNr Qjm QxY QF6 QaVD Qke QcB QY QT QaW Qnp Qap QaU QZ Qip QaK Qct Qcx Qa4 QqJ QaL QQ Qa7 QcW Qab Qai Qan QJ QaY Qac QbE QiZ Qaa QN Qam Qhr Qa9.
Import QaYf Qts QawN Qpf QiE Qak QG.
Import panSem.
Import Qsv QkT.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import alignment.
Import SourceSemantics.
Import QpU Qaq Qpf QgV QcZ QzU Q0T QEz.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.

Import QWU.

Import QU.
Import Qas.
Import QG QN QaS QJ.
Import Qbf.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.

Import QFd.
Import Qss BBPc Q6G QKp QrG QMB Q0b QKf QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo.
Import QPs QPz QNT.
Import Qte QaC Qec Q0P Qa66 QIa Qro Q7D Qrp QbdO Q6W Qaq5 Qap8 Qaq6 QbnS.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo Qaq5.
Import Qec QPs QPz QNT.

Import Qbp QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qke Qazm QalJ QfH QsQ Qb5 Qalc Qlb Qvk QaoX Qa4Q QeM Qmg QbD Qbge.
Import QaAo Qa1V QJf QU QiN QZ QbC QVk Q6S Q6w Qa5Q Qbt QaN QgK.
Import QdT QbE Qya Qar6.
Import QE3 Qbb QSZ QaUO Qag Q0T.
Import Qvm QVl QEz.
Import Qik QfL Qav QaV Qcl QcK Qwu Qcd Qbr Qa4q Qdc Qa4p.
Import QRv QaIK QaTP QaSU Qij QaTO Qa1S QaTN QaFM QaDk Qah QL1 QMJ Qazj QaxS Qaso Qts Q7W Qeg Qaf QcC Q0L.
Import QaY Q8Q.
Import QkH QVH QaRP QaCL Qde Qac Qa9 Qan.
Import QcA Qam.
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS Qap QkY Qmd QaXX Qja Qa4 Qql QqJ QcZ QcW QbO QE9 QmR Qaa Qqc QhV Qt4 Qae.
Import QaEs QBi Qvo QAe Qsc QQo QaH Qbv Qaz QaE Qa7.
Import QmG QaoZ Qs8 BBCopy QgR QAK QA7 QaJv QiE Qdo QaU Qfs Qbf QbM Qaq Qc5 Qaj QaK Qct Qak QaP QeE QSk Qax1 QvX QaTd QaYj QaPg QaTc Qavj Qb4 QbB QQ QaS QiO Qab Qai QaO QJ Qol QN QaG2 Qwi QG QaF QvH QKf QqT Qax.
Import QnY Qbcq QafA Qaq0 Qbcr QY Qpf.
Import HostMemory.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68.
Import QbmT QbfF Qbp6 QPb.
Import QGi QBL.
Import Q6p Qah2 Qpo Qap8 Qavn QaAz Qbw7.
Import Qaq5 QaxK Qaq6 QazI QTp Q2p QbS Qdm Qi0 QrS Qv4 QjF Qku QasP Q0P QaAA.
Import QdG QaF QaO QN2 Qase QaAB Qand QbTm QbTn QarA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcIJ Qal3 QcIK QcIL Qaq6 QaiA QajN.
Import QdK2 QbqU Qjm QPq.
Definition five_call (start:S)(x y:S) pc (byte:word 8):=let en:=frame_call_state(before_selection(dec_clock x))pc in
forall u ev rec,reached QG.entry_call start frame_dispatch_call en ->evaluate(frame_dispatch_call,en)=(None,u) ->
clock y<=clock u ->mapped en ->executing_stack_state x ev rec ->aligned_stack en ev rec ->placed_frame_buffer en ev ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words en u ev rec /\
forall z rv,evaluate(dispatcher,dispatch_entry en(w2w byte))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev.
Theorem five_or_stopped input ctxt s0 k (byte:word 8)(x y:S) credit j pc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n byte<>253 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection(dec_clock x))pc in
eval en frame_opcode_fetch=Some(ValWord(w2w byte)) ->
banked_buffer_head start x ->metered_head x ->reached QG.entry_call start frame_loop x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->gas_potential x credit ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
five_call start x y pc byte ->
(exists m,gas_potential y m /\m+5<=credit) \/cold y.
Proof.
intros D start NR Pc en Fetch Bank Meter Loop On Run Pot W NC Rule.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
pose proof Bank as(ev & rec & tail & origin & stack & Live & Nest & Spill & _ & _ & Buf & _).
destruct(frame_loop_enter x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock x))
by(eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]).
pose proof(reached_iteration_dispatch _ start(dec_clock x)y j pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(frame_iteration_split(dec_clock x)y j(proj1 Mx)Run W)as[Clean|(p & u & b & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
pose proof(reached_iteration_dispatch _ _(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Run W NC Pc)as Local0.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Local0 Run Call)as Time.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:aligned_stack en ev rec).
{ refine(aligned_stack_data x en ev rec eq_refl(conj Live _)).
destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _);unfold active_child in E,A;rewrite E in A;injection A as <-;exact L. }
destruct(Rule u ev rec Site Call Time(path_mapped _ _ _ _ M Site)Live Aligned(buffer_data_transfer x en ev eq_refl Buf)Fr Gap)as((Next & Keep) & Ret).
destruct(proj1(executing_stack_data u y ev rec (f_equal (@memory_globals _) End) Next))as(Et & Rt & _).
assert(Obs:observed_equal(dec_clock x)y ev rec).
{ intros a A;rewrite(f_equal (@memory 64 _)End:memory y=memory u);exact(Keep a A). }
destruct(runnable_or_cleanup (dec_clock x)y j Run W)as[Finish|Ready];[contradiction|].
destruct(frame_iteration_event(dec_clock x)y j (proj1 Mx) Run W)as(e & Event & _ & _).
assert(Em:empty_word x)by exact(installed_frame_words input ctxt s0 k _ _ x(strlit "evm_empty") D Loop ltac:(cbn;auto)).
assert(Debit:spendable y ev+5<=spendable(dec_clock x)ev \/cold y).
{ destruct e as[q|b0 q|b0 q h].
- exfalso;apply NC;exact(cleanup_actual_cost (dec_clock x)y j q (proj1 Mx) Run W Event).
- destruct Event as(p1 & z & rv & P1 & F1 & _ & Body & Ez);pose proof(fetched_byte_agrees(dec_clock x)p1 pc b0 byte P1 Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b0.
rewrite Pc in P1;injection P1 as <-.
left;change(spendable(state_frame y)ev+5<=spendable en ev);rewrite Ez;exact(Ret z rv Body).
- right;apply stopped_cold;exact(caught_stop (dec_clock x) y b0 q h j Mx Run W Event NC). }
destruct Debit as[Debit|Off];[left|right;exact Off].
assert(Bit:runnable_bit y ev rec<=1)by(unfold runnable_bit;destruct(_ && _)%bool;lia).
refine(nested_amount(dec_clock x)y ev rec tail origin stack credit 5 Nest (conj E(conj R(Qte.spill_chain_memory x(dec_clock x)ev rec _ eq_refl Spill))) Et Rt Obs _ (potential_memory x (dec_clock x) credit eq_refl eq_refl Pot)).
change(spendable y ev+1+runnable_bit y ev rec+5<=spendable(dec_clock x)ev+1+runnable_bit(dec_clock x)ev rec);rewrite(Ready ev rec E R);lia.
Qed.
Definition read_rule start lower byte := forall head x y j pc b,ready_round start lower byte head x y j pc b -> five_call start x y pc b.
Theorem range_ready_debit input ctxt s0 k lower byte precondition:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In byte packet_writers ->byte<>253 ->dispatch_ready byte precondition start lower ->
(forall a en u (b:word 8) ev rec,state_frame en=state_frame a ->reached QG.entry_call start frame_dispatch_call en ->
w2n b=byte ->eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->evaluate(frame_dispatch_call,en)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->executing_stack_state en ev rec ->placed_frame_buffer a ev ->placed_frame_buffer en ev ->
frame_record ev ->w2n rec+104<=w2n ev ->precondition a ev rec ->len_aligned en ev ->copy_ready en ->
bank_words en u ev rec /\
forall z rv,evaluate(dispatcher,dispatch_entry en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev) ->
read_rule start lower byte.
Proof.
intros D start Writer NR Ready Step head x y j pc b (At & Past & On & Run & Next & Time & Bank & Meter & W & NC & Byte & Pc & Fetch & NE & NS).
pose proof(reached_trans _ _ _ _ _ _ At(buffer_prefix_reached head x Past))as Loop.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Al:forall ev rec,executing_stack_state x ev rec ->len_aligned en ev).
{ intros ev rec ((Ev & _) & _);destruct Meter as(base & c & (_ & a & r & A & _ & L & _) & _).
unfold active_child in Ev,A;rewrite Ev in A;injection A as <-;exact L. }
pose proof(proj1(meter_ranges x en Meter eq_refl))as Copy.
assert(Buf:forall ev rec,executing_stack_state x ev rec ->placed_frame_buffer x ev).
{ intros ev rec ((Ev & _) & _);destruct Bank as(a & r & tl & root & st & Lv & _ & _ & _ & _ & B & _).
pose proof(proj1(proj1 Lv))as E;unfold active_child in *;rewrite E in Ev;injection Ev as <-;exact B. }
assert(Facts:forall u ev rec,reached QG.entry_call start frame_dispatch_call en ->evaluate(frame_dispatch_call,en)=(None,u) ->
clock y<=clock u ->executing_stack_state x ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
bank_words en u ev rec /\
forall z rv,evaluate(dispatcher,dispatch_entry en(w2w b))=(Some(panSem.Return rv),z) ->spendable z ev+5<=spendable en ev).
{ intros u ev rec Site Call Tu Live Fr Gap.
pose proof(range_ready_fields input ctxt s0 k lower byte precondition D Writer Ready head x y j pc b At Past On Run Next
ltac:(lia)Bank W NC Byte Pc Fetch NE NS ev rec Live Fr Gap)as Fields.
exact(Step en en u b ev rec eq_refl Site Byte Fetch Call ltac:(lia)(executing_stack_data x en ev rec eq_refl Live)
(executing_stack_data x en ev rec eq_refl Live)(buffer_data_transfer x en ev eq_refl(Buf ev rec Live))
(buffer_data_transfer x en ev eq_refl(Buf ev rec Live))Fr Gap Fields(Al ev rec Live)Copy). }

intros u ev rec Site Call Tu _ Live _ _ Fr Gap;exact(Facts u ev rec Site Call Tu Live Fr Gap).
Qed.
Theorem range_self_drop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
dispatch_ready 71 selfbalance_inputs start lower ->read_rule start lower 71.
Proof.
intros D start U P Ready.
refine(range_ready_debit input ctxt s0 k lower 71 selfbalance_inputs D _ _ Ready _);[unfold packet_writers;cbn[List.In];tauto|lia|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Head Al _.
unfold w2w in *;rewrite Byte in *.
destruct Head as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & T).
split.
- exact(proj1(light_self_metered input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Low Se Pe Fr Gap (lookup_indexes_frame a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix)
(readable_target_frame bs tx msg fence first a en ev Frame T)Al)).
- exact(self_five input ctxt s0 k lower en u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Low Se Pe Fr Gap (lookup_indexes_frame a en _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix)
(readable_target_frame bs tx msg fence first a en ev Frame T)Al).
Qed.
Theorem self_round input ctxt s0 k cut (x y:S) n j pc (b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
drop_premises start cut ->reached QG.entry_call start frame_loop x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut+1<clock y ->
banked_buffer_head start x ->metered_head x ->gas_potential x n ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
List.In (w2n b) [71] ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(exists m,gas_potential y m /\m+5<=n) \/QbqU.cold y.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
destruct(reached_frame_prefix start x(proj1 M)At)as(head & Top & Past).
refine(five_or_stopped input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In] in In;lia. }
destruct(classic(early_dispatch_exit(dec_clock x)b \/short_stack_at(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Case':early_dispatch_exit en b \/short_stack_at en b)by exact Short.
destruct(short_metered_dispatch en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(excluded_never en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In] in In |- *;tauto. }
destruct Light as(L71 & _).
refine(range_self_drop input ctxt s0 k(cut+1) D U P L71 head x y j pc b _).
cbn[List.In] in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qc6g.

Module QdK3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qa6X QnM Qa9 Qan QeM QeK Qa4 Qaz Qbv Qa7 Qg9 QJ QT QQ QaH QaJ QN QaE.


Import Qa0G Qvo Qaq Qlb Qqy.


Import Qan6 QaRM QNL QJf QQo QeY Qmg QaLh Qbp QPe Qls Qag QbC.

Import QHy QiE QhB Qij QdV QZ QKO.

Import extra.
Import panProps.
Import QdV Qbp QJf QNL QQo Qbb1 QaDk QaQS Qbar Qaj3 Qan6 QaEs QHy QaLh QY QT Qah QaW QiE Qij Qsc QaXS QsQ QZ Qaq Qlb Qls Qeg Qa7 QPe QeK QgC QeM QJ QeY Qmg Qa9 Qaz Qbv Qae.
Import Qbt QcR Qg7 Qan QN QfG Qa4 Qyn Qcs QhV Qab QKO Qbw6.
Import QU Qcj Qn7 QhI Qda QgS Qat Qao QQ QaK Qavn.
Import lemmas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qap8.
 
Definition positive_range(i:option(N*N)):bool:=match i with Some(l,_)=>99<?l|None=>false end.
Definition is_nullary_charge f:=bool_decide(f=strlit "charge_gas").
 
Fixpoint no_return (p:prog 64):bool:=match p with
| Seq a b=>no_return a && no_return b
| If _ a b=>no_return a && no_return b
| Raise _ _=>true
| _=>falls_through p end.
Lemma no_return_sound {F} p:no_return p=true ->forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->False.
Proof.
induction p;cbn[no_return];intros H x y rv E;try solve[pose proof(falls_through_sound _ H _ _ _ E)as Bad;contradiction].
- apply andb_true_iff in H as(A & B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in E.
+ injection E as -> <-;exact(IHp1 A _ _ _ L).
+ exact(IHp2 B _ _ _ E).
- apply andb_true_iff in H as(A & B).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]in E;try discriminate E.
destruct(negb _)in E;[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat lazymatch type of E with context[match ?q with _=>_ end]=>destruct q in E end;discriminate E.
Qed.
Section Paid.
Variable leaf:prog 64->bool.
Fixpoint must_pay (env:ranges)(p:prog 64):bool:=if leaf p then false else match p with
| panLang.Call(Some(None,None))f [e]=>is_nullary_charge f && positive_range(erange 6 env e)
| Seq a b=>must_pay env a || (no_return a && must_pay(after env a)b)
| If _ a b=>must_pay env a && must_pay env b
| Dec x _ e b=>must_pay(put env x(erange 6 env e))b
| DecCall x _ f args b=>must_pay(put env x(result_range f(List.map(erange 6 env)args)))b
| _=>false end.

Definition returning_flow (r:option(result 64)):Prop:=match r with None=>True|Some(panSem.Return _)=>True|_=>False end.
Lemma returning_launch r:returning_flow r ->launch_flow r.
Proof. destruct r as[[| | | |v|tag ex|evt]|];cbn;tauto. Qed.

Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64)(callee:funname->bool)(I:state 64 F->state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis move:forall o x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->I o x ->I o y.
Hypothesis here:forall o x,I o x ->I x x.
Hypothesis bound:forall o x,I o x ->active_child x ev /\spendable x ev<=spendable o ev.
Hypothesis phrase:forall o p x r y,invariant_check leaf callee p=true ->lreach root start p x ->I o x ->
evaluate(p,x)=(r,y) ->launch_flow r ->I o y.
Hypothesis calls:forall o k sh f args q,callee f=true ->
preserves_lexical_invocation root start(I o)(DecCall k sh f args q)f args.




Theorem must_pay_sound p:forall env o x r y,invariant_check leaf callee p=true ->must_pay env p=true ->
lreach root start p x ->fits env x ->I o x ->evaluate(p,x)=(r,y) ->returning_flow r ->spendable y ev+100<=spendable x ev.
Proof using M Fr move here bound phrase calls.
induction p;intros env og x r y Check Pay At Fit Own Run Flow;cbn[must_pay]in Pay;
lazymatch type of Pay with (if leaf ?q then _ else _)=true=>
destruct(leaf q)eqn:Hit;[discriminate Pay|];cbn[invariant_check]in Check;rewrite Hit in Check end;try discriminate Pay.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[val|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[q u]eqn:Body in Run;injection Run as <- <-.
refine(IHp _ og en q u Check Pay(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))_(move og x en eq_refl eq_refl eq_refl Own)Body Flow).
refine(fits_set env _ val _ x en _ _ Fit);[reflexivity|].
intros i R;exact(erange_value 6 env x Fit e i R val Ev).
- apply andb_true_iff in Check as(A & B).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 x))as Left.
destruct(evaluate(p1,x))as[[q|]u]eqn:L in Run.
+ injection Run as <- <-;apply orb_true_iff in Pay as[Pay|Pay].
* exact(IHp1 env og x _ u A Pay Left Fit Own L Flow).
* apply andb_true_iff in Pay as(Falls & _).
destruct q as[| | | |rv|? ?|?];try contradiction;exfalso;exact(no_return_sound p1 Falls _ _ _ L).
+ pose proof(lrs _ _ _ _ _ _ At(l_seqr p1 p2 x u L))as Right.
pose proof(phrase x p1 x None u A Left(here og x Own)L Logic.I)as Mid.
apply orb_true_iff in Pay as[Pay|Pay].
* pose proof(IHp1 env og x None u A Pay Left Fit Own L Logic.I)as Drop.
pose proof(proj2(bound _ _(phrase u p2 u r y B Right(here x u Mid)Run(returning_launch r Flow))))as Le.
lia.
* apply andb_true_iff in Pay as(_ & Pay).
pose proof(IHp2 _ x u r y B Pay Right
(after_sound p1 env x u(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))L Fit)Mid Run Flow)as Drop.
pose proof(proj2(bound _ _ Mid))as Le;lia.
- apply andb_true_iff in Check as(A & B);apply andb_true_iff in Pay as(Pa & Pb).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval x e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 x w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 env og x r y A Pa On Fit Own Run Flow)|exact(IHp2 env og x r y B Pb On Fit Own Run Flow)].
- lazymatch type of Pay with (match ?kind with _=>_ end)=true=>destruct kind as[[[dst|][handler|]]|]end;try discriminate Pay.
lazymatch type of Pay with (match ?args with _=>_ end)=true=>destruct args as[|e[|e2 es]]end;try discriminate Pay.
apply andb_true_iff in Pay as(Name & Rate);apply bool_decide_spec in Name;subst.
destruct(erange 6 env e)as[[lo hi]|]eqn:R;[|discriminate Rate];apply N.ltb_lt in Rate.
assert(Args:exists v,eval x e=Some v).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body OPT_MMAP]in Run.
destruct(eval x e)as[v|];[eauto|injection Run as <- <-;contradiction]. }
destruct Args as(v & V);destruct(erange_value 6 env x Fit e _ R v V)as(amt & -> & Low & _);cbn[fst]in Low.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
+ exfalso;exact(charge_never_returns _ _ _ _ Run).
+ pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(charge_call_exact e amt x y ev Mx Fr(proj1(bound _ _ Own))V Run)as Exact;lia.
- apply andb_true_iff in Check as(K & B).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
lazymatch type of At with lreach _ _ (DecCall ?key ?sh ?f ?args p)_=>
assert(Enter:QJ.entry_call x f args body ls rt)by(exists vs;auto);
pose proof(calls x key sh f args p K)as Call end.
destruct(evaluate(body,_))as[[ret|]u]eqn:E in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
destruct(_ && _)%bool eqn:Shape in Run;[|injection Run as <- <-;contradiction].
apply andb_true_iff in Shape as(A & C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[q v]eqn:Post in Run;injection Run as <- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont _ _ _ _ p x body ls rt value u Enter E A C))as AtNext.
pose proof(Call x body ls rt(Some(panSem.Return value))u At(here og x Own)Enter E Logic.I)as Mid.
lazymatch type of At with lreach _ _ (DecCall ?key ?sh ?f ?args p)_=>
assert(FitNext:fits(put env key(result_range f(List.map(erange 6 env)args)))next) end.
{ refine(fits_set env _ value _ x next _ _ Fit);[reflexivity|].
intros i R;exact(result_sound x u _ _ vs body ls rt value env i Mx Fit Args Lookup E R). }
pose proof(IHp _ x next q v B Pay AtNext FitNext(move x u next eq_refl eq_refl eq_refl Mid)Post Flow)as Drop.
change(spendable v ev+100<=spendable u ev)in Drop;change(spendable v ev+100<=spendable x ev).
pose proof(proj2(bound _ _ Mid))as Le;lia.
Qed.
End Paid.
Theorem paid_body_drop {F}(callee:funname->bool)(p:prog 64)env(h t:state 64 F)ev rec v:
mapped h ->frame_record ev ->
(forall o site f args,callee f=true ->calls_here site f args ->
preserves_lexical_invocation p h(paid_state h ev rec o)site f args) ->
invariant_check neutral_statement callee p=true ->must_pay neutral_statement env p=true ->fits env h ->
aligned_stack h ev rec ->evaluate(p,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Fr Sites Check Pay Fit Live Run.
refine(must_pay_sound neutral_statement p h ev callee(paid_state h ev rec)M Fr _ _ _ _ _ p env h h _ t Check Pay(lr0 _ _)Fit
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Logic.I).
- intros o x y Eq _ _;exact(paid_state_data h ev rec o x y Eq).
- intros o x W;exact(paid_state_here h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r y Ok At Own Ev Flow.
exact(ProofBatch0063.Qmg.lexical_check_sound p h(paid_state h ev rec o)(paid_state_data h ev rec o)(proj1 M)callee(Sites o)q Ok x r y At Own Ev Flow).
- intros o k sh f args q Ok;exact(Sites o(DecCall k sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.
End QdK3.

Module QdK4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QdV Qbp QJf QNL QQo Qbb1 QaDk QaQS Qbar Qaj3 Qan6 QaEs QHy QaLh QY QT Qah QaW QiE Qij Qsc QaXS QsQ QZ Qaq QKO Qlb Qa4 Qls Qeg QQ Qa7 QPe QeK QgC QeM Qan QJ QeY Qmg QN Qa9 Qaz Qbv Qae.
Import list.
Import Qa6X QnM Qa9 Qan QeM QeK Qa4 Qaz Qbv Qa7 Qg9 QJ QT QQ QaH QaJ QN QaE.
Import Qa0G Qvo Qaq Qlb Qqy.
Import Qan6 QaRM QNL QJf QQo QeY Qmg QaLh Qbp QPe Qls Qag QbC.
Import QHy QiE QhB Qij QdV QZ QKO.
Import QhV QaFM QaEs Qavn Qap8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import QdK3.
Example storage_pay:must_pay neutral_statement [](function_body guestFn_op_tstore)=true /\
must_pay neutral_statement [](function_body guestFn_op_sload)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma fits_none {F}(s:state 64 F):fits [] s.
Proof. intros x i L;discriminate L. Qed.

 
Theorem tstore_body_drop {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb v:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_tstore,h)=(Some(panSem.Return v),t) ->spendable t ev+100<=spendable h ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run.
refine(paid_body_drop tstore_allowed(function_body guestFn_op_tstore)[] h t ev rec v M Fr _ tstore_checked(proj1 storage_pay)(fits_none h)Live Run).
intro o.
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(paid_charge _ h ev rec M Fr Gap o site f args _ Here).
unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(paid_reader _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt q kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(paid_high h ev rec Fr Gap o x z W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
apply(paid_high h ev rec Fr Gap o x z W).
+ exact(transient_frame_keys x z args b ls rt q (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt q
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QdK4.

Module Qc6h.

Import Qbp QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qke Qazm QalJ QfH QsQ Qb5 Qalc Qlb Qvk QaoX Qa4Q QeM Qmg QbD Qbge.
Import QaAo Qa1V QJf QU QiN QZ QbC QVk Q6S Q6w Qa5Q Qbt QaN QgK.
Import QdT QbE Qya Qar6.
Import QE3 Qbb QSZ QaUO Qag Q0T.
Import Qvm QVl QEz.
Import Qik QfL Qav QaV Qcl QcK Qwu Qcd Qbr Qa4q Qdc Qa4p.
Import QRv QaIK QaTP QaSU Qij QaTO Qa1S QaTN QaFM QaDk Qah QL1 QMJ Qazj QaxS Qaso Qts Q7W Qeg Qaf QcC Q0L.
Import QaY Q8Q.
Import QkH QVH QaRP QaCL Qde Qac Qa9 Qan.
Import QcA Qam.
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS Qap QkY Qmd QaXX Qja Qa4 Qql QqJ QcZ QcW QbO QE9 QmR Qaa Qqc QhV Qt4 Qae.
Import QaEs QBi Qvo QAe Qsc QQo QaH Qbv Qaz QaE Qa7.
Import QmG QaoZ Qs8 BBCopy QgR QAK QA7 QaJv QiE Qdo QaU Qfs Qbf QbM Qaq Qc5 Qaj QaK Qct Qak QaP QeE QSk Qax1 QvX QaTd QaYj QaPg QaTc Qavj Qb4 QbB QQ QaS QiO Qab Qai QaO QJ Qol QN QaG2 Qwi QG QaF QvH QKf QqT Qax.
Import QnY Qbcq QafA Qaq0 Qbcr QY Qpf.
Import HostMemory.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import Parameters.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics Parameters.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68.
Import QbmT QbfF Qbp6 QPb.
Import QGi QBL.
Import Q6p Qah2 Qpo Qaq5 Qap8 Qavn QaAz Qbw7 Qaq6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qb69 QdK4.
Lemma nullary_hundred {F}(en z:state 64 F)op f p rv ev:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(p,One)) ->mapped en ->
(forall v u,evaluate(p,set_locals FEMPTY(dec_clock(dispatch_entry en op)))=(Some(panSem.Return v),u) ->
spendable u ev+100<=spendable en ev) ->
evaluate(dispatcher,dispatch_entry en op)=(Some(panSem.Return rv),z) ->spendable z ev+100<=spendable en ev.
Proof.
intros(cost & R)Fn M Pay Body.
destruct(dispatch_route_sound _ _ _ R(dispatch_entry en op)eq_refl)as(_ & Eq & _);rewrite Eq in Body.
destruct(nullary_leaf_returns f p(dispatch_entry en op)z rv(proj1 M)(nullary_lookup _ _ Fn)Body)as(v & last & E & Mem & _).
pose proof(Pay v last E)as Drop.
unfold spendable,cell_nat,gas_cell in *;rewrite Mem;exact Drop.
Qed.
Theorem range_transient_drop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
dispatch_ready 93 transient_table start lower ->read_rule start lower 93.
Proof.
intros D start Ready.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
refine(range_ready_debit input ctxt s0 k lower 93 transient_table D _ ltac:(lia) Ready _);[unfold packet_writers;cbn[List.In];tauto|].
intros a en u b ev rec Frame Site Byte Fetch Run Low Sa Se Pa Pe Fr Gap Fields Al _.
assert(Tab:transient_table en ev rec).
{ destruct Fields as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & J).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;split.
- exact(runtime_tables_data a en _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal (@memory_globals _)Frame)(f_equal (@memaddrs 64 _)Frame)(f_equal (@be 64 _)Frame)).
- rewrite(f_equal (@globals 64 _)Frame:globals en=globals a);exact J. }
destruct(transient_table_bounds input ctxt s0 k en ev rec D Site Tab)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k en D Site)as(block & kb & Lo & Kal & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k en _ _ D Site (reached_root _ _))as(b' & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k en bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in *;rewrite Byte in *.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- exact(proj1(tstore_dispatch_metered en u ev rec bs pl rows n bo arr tx log builder msg fence first kb
(path_mapped _ _ _ _ M Site)Fr Gap(conj Se Al)R Key ltac:(change sourceBase with 2701131776 in Lo;lia)Space Before After J Cap Sk Order Fetch Run)).
- intros z rv Disp.
assert(Fn:FLOOKUP guest_table(strlit "op_tstore")=Some([],(function_body guestFn_op_tstore,One)))by(vm_compute;reflexivity).
refine(nullary_hundred en z _ _ _ rv ev tstore_route Fn Ms _ Disp);intros v y Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry en(n2w 93))))in *.
pose proof(rt_same en h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
assert(Lo8:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo8 Space)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Good.
change(w2n heap_limit)with scratchStart in Lim.
exact(tstore_body_drop h y bs pl rows n bo arr tx log builder msg fence first ev rec kb v
Ms Good(proj1(proj1 Se))Fr Gap Key ltac:(lia)Before After J Cap Sk Order(conj Se Al)Body).
Qed.
End Qc6h.

Module Qc6i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qss QkG QE1 Q0P QD0 QgR Qbb3 Qxx QiE Qdo QTp QaU Qec Qfs Qbf QbM QbL Qaq Qc5 Qaj QbS QbB QQ QJi QCm QcW QbO QaO Qxv QyC QJ Qv4 Q2p QRZ QN QG QaF QbD QhV QuL Qax.
Import SourceSemantics.
Import QiW QPs QPz QNT Qdk Qfb QYb QIa Qagh Qav8 QbnR.
Import QnJ QXu Qa66 QeI Qsx.
Import QaKF QbjP QD0 Qbb6 QCQ QrB QQo QaPV Qbaq QbfE QgR QkY Qrp Qro QrG QRZ.
Import Qb5 QaW QbO Qc7 QhE QaG QhP QaS Qac.
Import QiH Qaw Qcm Qbk Qah QbH Qad Qae Qaa.
Import QeP Qfd.
Import Qiw QiD Qej.
Import Qf2 Qao Qan Qbg Qa7 Qa4 QhH Qe5.
Import QdV Qir Qee QaU Qjf QaO QaF QbC Qag.
Import Qii QiR Qhp.

Import QDW QD1 QDn QE7 Qm9 QcX QET Qj7.

Import Qrm QahB.
Import QrQ Q0N QcT QhN Qno.
Import QaiN Qbp QJx Qa0 QmZ Qty Qaia QahG.
Import Qea Qel Qais.

Import QB6 Qk4.
Import Quq Qok QsI.
Import Qr0 QbS QfH Qcn Qlu QwF Qca.
Import QCV Qfs.
Import QHN Qv7.
Import Qj4 QcW Qjy QEw QFz.
Import Qqi Qij Qdy Qai QeE Qb4 QG Qav QbB Qak QdL QbM.
Import QCW QJC.
Import QIA QxP QFF Qm2 QEx QpI.
Import QX8.
Import QEm QmR.
Import QsJ QahH Qt4 QE9.
Import Qbt.
Import QGa Q3W.
Import Qwm Qg0 Qbo ProtectedGlobal.
Import Qahl QQv Qim Qjw.
Import Qaj QhS Qac9 QsZ Qbf Qc5 Qec Qdj.
Import QLT Qat QBY QLd Qpo.
Import QaB.
Import QsH.
Import QaaS QPe QeB.
Import QafI Qafp QJi Q5z QHy QeY.
Import QIJ Qait Qagl Qaib QaiO Qaji Qqt QlI QqU Qw3 Qlj QG7 Qql Qvw.
Import QzB Qagm QAb QajG QCm QyS.
Import QN QT QU Qhm Q4v QZ QY Qaq QQ QUW Qlc Qct QdN QbE QhV Qax Qcu QbL QaT Qa6 QhI QaC QaK.
Import QiE QhB Qi0 Qnl QnN Qdo Qnx Qfg.
Import QgK Qa8 QbD.
Import QaiL QV9 QYy Q2L QJ Qaf Qab QdT QaI QbA QhG Qc0.
Import QKv Qakr.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagm Qpz QKV.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qoq Qow QlN QoB QVn Q3U Q5j QDw Q1n QZ4 Qo0 QCY QZT QB5.
Import Q6i QoD QyO QgQ.
Import Qabe.

Import Q5a.
Import Qeq Qc7 QoP QaK Qco QaS QhT QbM QdL QaF QaO QbB Qca QbA Qlu QBb.

Import Qk4 QaU Qea Qaq Qmk Qbf QiO QaB QDJ QbO QdV.
Import QDQ Qmt Qeg QgV QDo Qok Qrk QpI Qcu.
Import Qks.
Import QbX Qck Qb4.
Import Qtw.
Import QcU QKj Qc2 QeX QHJ.
Import Qqq QKU Qf8 Qu9.
Import Qg1 Qe6 Qc5.
Import Qq0 QAd QdK QeT Qdg QyL Qcn.
Import QIp QxK QjA Qbs Qbg.
Import QtJ Qfb Qdk Qob.


Import Q89.
Import QMf Qabf.
Import Qabx Qwu.
Import QabG QabH.
Import Qade Qacw QacU Qic QJp Qct Qaby Qk1 QbE.
Import Qadw.
Import QadN Qadx Qpz Qa4 Qbt.
Import QVE QyS Q6R QgK Qakq.
Import Qabg Qya Qna Qbp Qj7 Qir Qhp QiR QdN QaW Qii QbL.
Import QBT Qagl Qro Q7D Qafg QbbY Qa8j Qa5A Qbaa Q4v QIc Qai5 QhI Qjg.
Import QEH QPv QAb.
Import QsJ QEm QIJ Qq8 QHS Ql3 Qip QGh QzT QiZ Qqb Qhl QiN Qij QcW.

Import Qbd.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ Qaf QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qbe QaH Qaw Qbi QfB Qaz Qa8 Qi9.
Import Qni.
Import Qaip Qam Qb8 QaQ QzB QWR.
Import Ast HostMemory.
Import Qa4M Qbh3 QaLm QhB QvX QhV.
Import QpU QaKK Qa0K Qa0L QaRS Qa51 Qa52 Qa53 Qa17 Qahn Qa54 Qa18 QaX1 QaSX QaAR QaLq Qa55 Qa56 Qaz0 QSs QaE7 QaNr Qjm QxY QF6 QaVD Qke QcB QY QT QaW Qnp Qap QaU QZ Qip QaK Qct Qcx Qa4 QqJ QaL QQ Qa7 QcW Qab Qai Qan QJ QaY Qac QbE QiZ Qaa QN Qam Qhr Qa9.
Import QaYf Qts QawN Qpf QiE Qak QG.
Import panSem.
Import Qsv QkT.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import alignment.
Import SourceSemantics.
Import QpU Qaq Qpf QgV QcZ QzU Q0T QEz.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.

Import QWU.

Import QU.
Import Qas.
Import QG QN QaS QJ.
Import Qbf.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.

Import QFd.
Import Qss BBPc Q6G QKp QrG QMB Q0b QKf QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo.
Import QPs QPz QNT.
Import Qte QaC Qec Q0P Qa66 QIa Qro Q7D Qrp QbdO Q6W Qaq5 Qap8 Qaq6 QbnS.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68 QGi QBL.
Import Q6p Qpo Qaq5.
Import Qec QPs QPz QNT.

Import Qbp QaVy Qa4x QaDp QaGY QbmU Qbpw QbpK Qbd0 Qan6 Qke Qazm QalJ QfH QsQ Qb5 Qalc Qlb Qvk QaoX Qa4Q QeM Qmg QbD Qbge.
Import QaAo Qa1V QJf QU QiN QZ QbC QVk Q6S Q6w Qa5Q Qbt QaN QgK.
Import QdT QbE Qya Qar6.
Import QE3 Qbb QSZ QaUO Qag Q0T.
Import Qvm QVl QEz.
Import Qik QfL Qav QaV Qcl QcK Qwu Qcd Qbr Qa4q Qdc Qa4p.
Import QRv QaIK QaTP QaSU Qij QaTO Qa1S QaTN QaFM QaDk Qah QL1 QMJ Qazj QaxS Qaso Qts Q7W Qeg Qaf QcC Q0L.
Import QaY Q8Q.
Import QkH QVH QaRP QaCL Qde Qac Qa9 Qan.
Import QcA Qam.
Import QsJ QsK QNL QXu QbdP Qas QGa QT Qnp QhS Qap QkY Qmd QaXX Qja Qa4 Qql QqJ QcZ QcW QbO QE9 QmR Qaa Qqc QhV Qt4 Qae.
Import QaEs QBi Qvo QAe Qsc QQo QaH Qbv Qaz QaE Qa7.
Import QmG QaoZ Qs8 BBCopy QgR QAK QA7 QaJv QiE Qdo QaU Qfs Qbf QbM Qaq Qc5 Qaj QaK Qct Qak QaP QeE QSk Qax1 QvX QaTd QaYj QaPg QaTc Qavj Qb4 QbB QQ QaS QiO Qab Qai QaO QJ Qol QN QaG2 Qwi QG QaF QvH QKf QqT Qax.
Import QnY Qbcq QafA Qaq0 Qbcr QY Qpf.
Import HostMemory.
Import QnY QH4 QlL QsK QnJ QgR QAK QA7 Qfs Qbf QbM Qc5 Qaj QvX Qb4 QbB QiO QaO QeI QwH QrA QNv Qwi QaF QvH Qzh QqT QtN.
Import QPV.
Import Qol Qm0 Qdo.
Import Qpy QaA QOE QdT QaK QbA QbE Qbx Qup QB1 Qar Qc0 QhG Qad Qb0.
Import Qk6 Q42 QJf QOw Qel Qnp QpB Qcj Qak Qmd Qja QbC QqJ Qea QhW Qg6 Qqc Qae.
Import Q0a Q6D Qsi Qzg Qaz Qa7.
Import QsJ QWh QNL QXu QRv QhS QiE Qap QkY QaU Qql QcZ QcW QbO Qai Qaa QG QhV Qt4.
Import QV3 Qts.
Import Q1L BBCopy Qct QgK QaS.
Import QdV Qbp QiG QpU Qas QT QU Qaq Qa4 Qpf Qvm QVo QgV Qy2 QGJ QQ QYl QRR QjJ Qab QhI Qty QJ Qac Qag Qjw QN Qao.
Import QMy QY QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.

Import QdV QpU Qna Qas Qel QY QT QU QpB QdT QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QM3 Q6n Qpf Qvm Qtl QxD QgV QQ QcZ Qea Qab Qai QJ QhW Qg6 Qbx Qaa QaH QB1 QN Qqc Qar QG Qb0 Qae.
Import Qac QOw QVl QlI Qk6 Qij.
Import lemmas.
Import asm.
Import alignment.
Import SourceSemantics.
Import QmG QpU Qdo QaU Qaq QaK Qct Qak Qpf QgV QQ QcZ QbO QjJ Qab QzU Qai QJ Qaa QN Q0T QEz QG.
Import QOw QWh QWs QMy QM3 Q1O QSk.
Import QaP Qaz QOm.
Import QWu.
Import QS7 QVW QaE.
Import QWr QWV QUD QSh QV5 QT QHQ QV4.
Import QFd.
Import QWU QCQ.
Import QD0.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaS QJ QbM.
Import Qbf.
Import SourceSemantics.
Import QbO.

Import QbM.
Import QzB Qct Qax Qdy QeE Qaa.
Import QGN QFS QmG Qt8 Qeg QaK Qdo Qqt QfH QY QaU QZ Qac Qab.
Import Qrp Qro QBT QuL Qej QlI Qcu QeP.
Import Qyx QIW Qad Qv9 QOV Qbi.
Import QHc QJe Qap QRd.
Import QsK QtH QnJ QbD QJX QjJ QSg QeI QBX Qb4 QdL Qfs QaF QaO QbB Qc5 Qaj Qsx QkY Qv4.
Import QOS Qdn Qde.
Import QcN Qbr Qbb QaA Qwu Qc1 QdZ QaV QE3 QiS QVN Qak Qav QQ Qai QFI QgR BBCopy.
Import QCQ QFd QD0 QrB Qt9.
Import SourceSemantics.
Import QtN.
Import QnJ QFd.
Import Qss BBPc Q6G Q6W QKp QrG QIa QMB Q0b QwH QeI Qzh QKf QqT Qol QHQ Qs8 QSk QM3 QWs Q68.
Import QbmT QbfF Qbp6 QPb.
Import QGi QBL.
Import Q6p Qah2 Qpo Qap8 Qavn QaAz Qbw7.
Import Qaq5 QaxK Qaq6 QazI QTp Q2p QbS Qdm Qi0 QrS Qv4 QjF Qku QasP Q0P QaAA.
Import QdG QaF QaO QN2 Qase QaAB Qand QbTm QbTn QarA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcIJ Qal3 QcIK QcIL Qaq6 QaiA QajN.
Import Qc6h Qb69.
Theorem transient_round input ctxt s0 k cut (x y:S) n j pc (b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
drop_premises start cut ->reached QG.entry_call start frame_loop x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut+1<clock y ->
banked_buffer_head start x ->metered_head x ->gas_potential x n ->
source_work statement_steps frame_iteration(dec_clock x)=Some j ->~cleanup_step(dec_clock x)y j ->
List.In (w2n b) [93] ->eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
(exists m,gas_potential y m /\m+100<=n) \/QbqU.cold y.
Proof.
intros D start(Layout & U & P & Warm & Light & _)At On Run Next Time Bank Meter Pot W NC In Pc Fetch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
destruct(reached_frame_prefix start x(proj1 M)At)as(head & Top & Past).
refine(charged_or_stopped input ctxt s0 k b x y n j pc D _ Pc Fetch Bank Meter At On Run Pot W NC _).
{ cbn[List.In] in In;lia. }
destruct(classic(early_dispatch_exit(dec_clock x)b \/short_stack_at(dec_clock x)b))as[Short|Long].
{ intros u ev rec Site Call _ Me Live Al Buf Fr Gap.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
assert(Case':early_dispatch_exit en b \/short_stack_at en b)by exact Short.
destruct(short_metered_dispatch en u ev rec b Case' Fetch Me Fr Gap Al Call)as(B & _ & _).
split;[exact B|intros z rv Body;exfalso].
refine(excluded_never en z ev rec b rv _ Case' Me Fr(proj1(proj1 Al))Body).
rewrite funded_residual_bytes_checked;cbn[List.In] in In |- *;tauto. }
destruct Light as(_ & _ & _ & Tr & _).
refine(Qc6h.range_transient_drop input ctxt s0 k(cut+1) D Tr head x y j pc b _).
cbn[List.In] in In;destruct In as[H|[]].
repeat split;try assumption;try(symmetry;exact H);intro Q;apply Long;[left|right];exact Q.
Qed.
End Qc6i.

Module QdK5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qa6X QnM Qa9 Qan QeM QeK Qa4 Qaz Qbv Qa7 Qg9 QJ QT QQ QaH QaJ QN QaE.


Import Qa0G Qvo Qaq Qlb Qqy.


Import Qan6 QaRM QNL QJf QQo QeY Qmg QaLh Qbp QPe Qls Qag QbC.

Import QHy QiE QhB Qij QdV QZ QKO.

Import extra.
Import panProps.
Import QdV Qbp QJf QNL QQo Qbb1 QaDk QaQS Qbar Qaj3 Qan6 QaEs QHy QaLh QY QT Qah QaW QiE Qij Qsc QaXS QsQ QZ Qaq Qlb Qls Qeg Qa7 QPe QeK QgC QeM QJ QeY Qmg Qa9 Qaz Qbv Qae.
Import Qbt QcR Qg7 Qan QN QfG Qa4 Qyn Qcs QhV Qab QKO Qbw6.
Import QU Qcj Qn7 QhI Qda QgS Qat Qao QQ QaK Qavn.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import QdV Qbp QJf QNL QQo Qbb1 QaDk QaQS Qbar Qaj3 Qan6 QaEs QHy QaLh QY QT Qah QaW QiE Qij Qsc QaXS QsQ QZ Qaq QKO Qlb Qa4 Qls Qeg QQ Qa7 QPe QeK QgC QeM Qan QJ QeY Qmg QN Qa9 Qaz Qbv Qae.
Import list.
Import Qa6X QnM Qa9 Qan QeM QeK Qa4 Qaz Qbv Qa7 Qg9 QJ QT QQ QaH QaJ QN QaE.
Import Qa0G Qvo Qaq Qlb Qqy.
Import Qan6 QaRM QNL QJf QQo QeY Qmg QaLh Qbp QPe Qls Qag QbC.
Import QHy QiE QhB Qij QdV QZ QKO.
Import QhV QaFM QaEs.
Import Qhm Qavn Qap8.
Import QN2 QaO QgT QaF QdG QgF.
Import QaAz Qa4x Qase QaAB.
Open Scope N_scope.
Import ListNotations.
Import Qand Qanc.
Import QcHJ QaLJ QrL.
Definition warm_low:=List.fold_left lower_price [strlit "is_warm_storage_key"] (sharp_low |+ (strlit "sk_make",1700)).
Lemma warm_ok F:@normal_env F (normal_lookup warm_low).
Proof.
refine(lower_prices_sound F _ _ (put_body_bound _ _ [(strlit "addr",One);(strlit "key",One)] _ One _ low_env _ (QcHJ.key_budget F))).
vm_compute;reflexivity.
Qed.
Definition early_table (f:funname):=if bool_decide(f=strlit "get_storage") || bool_decide(f=strlit "warm_storage_key") then None else normal_lookup warm_low f.

 
Lemma early_table_sound F:@normal_env F early_table.
Proof. intros f args p sh n L;unfold early_table;destruct (_ || _)%bool;[discriminate|exact(@warm_ok F f args p sh n L)]. Qed.
Definition load_early:=Eval vm_compute in match before neutral_statement 100 early_table gate_calls [] (function_body guestFn_op_sload) with Some n=>n|None=>0 end.
Definition store_early:=Eval vm_compute in match before neutral_statement 100 early_table gate_calls [] (function_body guestFn_op_sstore) with Some n=>n|None=>0 end.
Lemma load_early_checked:before neutral_statement 100 early_table gate_calls [] (function_body guestFn_op_sload)=Some load_early.
Proof. vm_compute;reflexivity. Qed.
Lemma store_early_checked:before neutral_statement 100 early_table gate_calls [] (function_body guestFn_op_sstore)=Some store_early.
Proof. vm_compute;reflexivity. Qed.

Local Definition scratchStart:N:=2952790016.
 
Theorem poor_handler {F} fn (h t:state 64 F) ev rec kb kaddr n r k:
List.In fn [guestFn_op_sload;guestFn_op_sstore] ->mapped h ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n kaddr+52<=scratchStart ->
(forall p u,reached(function_body fn)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord kaddr)) ->
aligned_stack h ev rec ->spendable h ev<100 ->
before neutral_statement 100 early_table gate_calls [] (function_body fn)=Some n ->
evaluate(function_body fn,h)=(r,t) ->r<>Some TimeOut ->source_work statement_steps (function_body fn) h=Some k ->k<=n.
Proof.
intros In M Fr Gap Kb Fit Fits All Live Poor Quote Run Nt Paid.
assert(Handler:List.In fn key_handlers) by(unfold key_handlers;cbn[List.In] in *;tauto).
assert(Sites:forall o site f args,gate_calls f=true ->calls_here site f args ->
preserves_lexical_invocation (function_body fn) h (paid_state h ev rec o)site f args).
{ intros o site f args Ch Here.
unfold gate_calls in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- refine(paid_charge _ h ev rec M Fr Gap o site f args _ Here).
unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H].
- exact(paid_reader _ h ev rec M o site f args Ch Here).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
destruct(storage_key_around fn h x z site args b ls rt q kb Handler (proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(paid_high h ev rec Fr Gap o x z W);[intros k0 _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt q z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn(strlit "is_warm_storage_key")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(rv & ->).
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z rv kaddr C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(paid_high h ev rec Fr Gap o x z W);[intros k0 _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))). }
refine(before_sound neutral_statement 100 early_table gate_calls (function_body fn) h ev(paid_state h ev rec)M Fr _ _ _ _ _ (early_table_sound F) Poor (function_body fn) [] h r t n k Quote(lr0 _ _)(fits_none h)
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))Run Nt Paid).
- intros o x y Eq _ _;exact(paid_state_data h ev rec o x y Eq).
- intros o x W;exact(paid_state_here h ev rec o x W).
- intros o x W;exact(conj(proj1(proj1(proj1(proj1 W))))(proj2(proj2 W))).
- intros o q x r0 y Ok At Own Ev Flow.
exact(ProofBatch0063.Qmg.lexical_check_sound (function_body fn) h(paid_state h ev rec o)(paid_state_data h ev rec o)(proj1 M)gate_calls(Sites o) q Ok x r0 y At Own Ev Flow).
- intros o k0 sh f args q Ok;exact(Sites o(DecCall k0 sh f args q)f args Ok(conj eq_refl eq_refl)).
Qed.

Print load_early.
Print store_early.
End QdK5.

Module Qcgy.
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
Import list.
Import extra.
Import ffi.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import panSem.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import list rich_list.

Import QnY Qss QzV QjR Qs8 QoT QkG QE1 QOS QXh QKC QsK QrB QGN QgR QT QMc QNT Qj4 QU Qm5 QFF QaU Qec QiW Qfs Qbf QbM Qc5 QIa Qaj Qak QaG QVU QPs QPz Qa4 QpV Qdk QbB QQ QgB QaCv Qaq5 QaCZ QaC0 QaxK QaC1 Qav8 QaAy QaBu Qap8 QaBt QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qauv QEE Qro Qab Qte Qai QaO QeI Qtw QJ QaBv Qol QPA QN Qun Qsx QG QaF QbD Qax.
Import QkY.

Import QAR.
Import Qaoq.
Import Qas7.
Import Qasd.

Import QLM Qs8 Qm6.
Import Qagr QNw Qanz QFX QatY.
Import QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr QzC Qoq QgQ Ql9 QoD Qai Qow Qjz QjI QhK QtZ QhQ QAz QlN QeS QMt QCc Qy3 Qzh QqT QtN QYW.
Import QvX QMr QJF QAQ QvH QA7 QAK QzV.
Import QasO.
Import QaP QPh QY2 Qm6 Qaa QN.
Import Qaxl.
Import Qaq5 QaxK Qav8 Qauv QaAA QaGD Qayo QBV Qazm QRv QSZ Qaz QalJ QrB QbD QhV Qoc QaS.
Import QdG QaF QaO QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG.
Import Qfb Qdk QdE Qax8 Qax7 Qtw QbB QQo QaCX Qmg.
Import Qwv QBv QrX Qsa Qvt QFv QVY.
Import Qase QaDD QaAB Qand QarA Qal3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qapi QdK5.
Definition storage_cheap:=Eval vm_compute in N.max (route_steps 84+(4+load_early)) (route_steps 85+(4+store_early)).
Lemma load_route_steps:dispatch_route (n2w 84:word 64) dispatcher=Some(route_steps 84,Some(nullary_leaf(strlit "op_sload"))).
Proof. vm_compute;reflexivity. Qed.
Lemma store_route_steps:dispatch_route (n2w 85:word 64) dispatcher=Some(route_steps 85,Some(nullary_leaf(strlit "op_sstore"))).
Proof. vm_compute;reflexivity. Qed.
Lemma load_steps_bound:route_steps 84+(4+load_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Lemma store_steps_bound:route_steps 85+(4+store_early)<=storage_cheap.
Proof. vm_compute;discriminate. Qed.
Theorem poor_round input ctxt s0 k (x y:S) i j pc (b:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_iteration x ->
evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some i ->~cleanup_step x y i ->
List.In (w2n b) [84;85] ->eval x(gas_load(strlit "ev")0)=Some pc ->
let en:=frame_call_state(before_selection x)pc in
eval en frame_opcode_fetch=Some(ValWord(w2w b)) ->source_work statement_steps dispatcher (dispatch_entry en (w2w b))=Some j ->
poor_frame x ->j<=storage_cheap.
Proof.
intros D start Iter Run W NC In Pc en Fetch J (ev & rec & Al & Fr & Gap & Poor).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_iteration_dispatch _ start x y i pc(proj1 Mx)Iter Run W NC Pc)as Site.
destruct(frame_iteration_split x y i(proj1 Mx)Run W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(iteration_dispatch_work x y i(proj1 Mx)Run W)as[Clean|(p & b' & z & j2 & P1 & F1 & J2 & Ends)];[contradiction|].
rewrite Pc in P1;injection P1 as <-.
pose proof(fetched_byte_agrees x pc pc b' b Pc Pc F1 Fetch)as Same;apply(proj1(w2n_11 _ _))in Same;subst b'.
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(dispatch_key_limits input ctxt s0 k en D Site)as(bs & kb & Bs & Key & Fit & Fits).
change(w2n Qae.heap_limit)with 2952790016 in Fit,Fits.
assert(Ran:exists r,evaluate(dispatcher,dispatch_entry en(w2w b))=(r,z) /\r<>Some TimeOut).
{ destruct Ends as[(rv & E & _)|(exn & h & E & _)];eexists;(split;[exact E|discriminate]). }
destruct Ran as(r & Ran & Nt).
assert(One:forall v f body n,w2n b=v ->dispatch_route(n2w v:word 64)dispatcher=Some(route_steps v,Some(nullary_leaf f)) ->
FLOOKUP guest_table f=Some([],(function_body body,One)) ->List.In body [guestFn_op_sload;guestFn_op_sstore] ->
before neutral_statement 100 early_table gate_calls [] (function_body body)=Some n ->j<=route_steps v+(4+n)).
{ intros v f body n Byte Route Fn Member Quote.
assert(Word:(w2w b:word 64)=n2w v)by(unfold w2w;now rewrite Byte).
rewrite Word in *.
pose proof(local_nullary_body _ _ en u _ _ _ (ex_intro _ _ Route) Fn (reached_root _ _) Fetch Me Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(dispatch_entry en(n2w v))))in *.
assert(All:forall p u0,reached(function_body body)h p u0 ->FLOOKUP(globals u0)Qbv.sk_key=Some(ValWord(block_key_address bs))).
{ intros p u0 Here;pose proof(reached_trans _ _ _ _ _ _ Body Here)as Path.
destruct(initialized_dispatch_storage_key input ctxt s0 k en p u0 D Site Path)as(b1 & B1 & Sk).
rewrite(dispatch_block_same en u0 _ (proj1 Me) Path),Bs in B1;injection B1 as <-;exact Sk. }
pose proof(dispatch_route_sound _ _ _ Route(dispatch_entry en(n2w v))eq_refl)as(_ & Eq & Price).
rewrite Eq in Ran.
destruct(source_work_total statement_steps(nullary_leaf f)(dispatch_entry en(n2w v)))as(l & L);rewrite L,J in Price.
assert(j=route_steps v+l)by exact(some_same _ _ Price);subst j.
destruct(nullary_leaf_cost f _ _ z r l(Me:mapped(dispatch_entry en(n2w v)))Fn Ran Nt L)as(r' & u' & h' & E' & Nt' & H' & Le).
pose proof(poor_handler body h u' ev rec kb(block_key_address bs)n r' h' Member(Me:mapped h)Fr Gap Key Fit Fits All
(aligned_stack_data x h ev rec eq_refl Al)Poor Quote E' Nt' H');lia. }
cbn[List.In] in In;destruct In as[H|[H|[]]].
- refine(N.le_trans _ _ _ (One 84 _ _ _ (eq_sym H) load_route_steps _ (or_introl eq_refl) load_early_checked) load_steps_bound).
vm_compute;reflexivity.
- refine(N.le_trans _ _ _ (One 85 _ _ _ (eq_sym H) store_route_steps _ (or_intror(or_introl eq_refl)) store_early_checked) store_steps_bound).
vm_compute;reflexivity.
Qed.
Definition storage_rounds root (start:S):=forall s t credit j b i,
reached root start frame_loop s ->mapped s ->driver_active s ->clock s<>0 ->gas_potential s credit ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->driver_active t ->source_work statement_steps frame_iteration(dec_clock s)=Some j ->
List.In (w2n b) [84;85] ->~cleanup_step(dec_clock s)t j ->open_round (dec_clock s) t b i ->j<=139+i ->
j<=139+storage_cheap \/exists m,gas_potential t m /\m+100<=credit.
Theorem storage_from_raised input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
funded_premises (set_clock(k+3)s0) 1 ->storage_rounds QG.entry_call start.
Proof.
intros D start Prem s t credit j b i At M Act Tick Pot Run Act' W In NC (pc & Pc & Fetch & I) Le.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
destruct Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(more_tick 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply more_start).
assert(Run':evaluate(frame_iteration,dec_clock x)=(None,y))by(rewrite Dx;apply more_run;[exact Run|discriminate]).
assert(On:enters_loop frame_guard x=true)by(apply more_enters;[exists v;auto|lia]).
assert(On':enters_loop frame_guard y=true)by(apply more_enters;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)frame_loop x)by(rewrite Up;exact(reached_more 3 _ _ _ _ At)).
destruct(reached_frame_prefix _ _ (proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j2 & W2).
assert(NC2:~cleanup_step(dec_clock x)y j2).
{ intro Clean;apply NC;rewrite Dx in Clean;exact(raised_cleanup 3 (dec_clock s) t j j2 (proj1 M) Run W Clean). }
assert(Pc2:eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc)by(rewrite Dx,more_eval;exact Pc).
assert(Fetch2:eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b))).
{ rewrite Dx;change(frame_call_state(before_selection(more 3(dec_clock s)))pc)with(more 3(frame_call_state(before_selection(dec_clock s))pc));rewrite more_eval;exact Fetch. }
destruct(storage_round input ctxt s0(k+3)1 x y credit j2 pc b D(funded_premises_suffice _ _ Prem)Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter
(more_potential 3 s credit Pot)W2 NC2 In Pc2 Fetch2)as[(m & Pm & Deep)|Poor].
- right;exists m;split;[exact(less_potential 3 t m Pm)|exact Deep].
- left.
assert(Poor':poor_frame(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(aligned_stack_data x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC In Pc Fetch I Poor')as Small.
lia.
Qed.
End Qcgy.

Module Qc6j.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qal4 QbqU QbZW Qb68 QRZ.
Import Qbxr Qcgx.
Import QbBa.
Import Qb69.
Import QbJt.
Import QaVd.
Import QbZX Qc6g Qc6i.
Definition five_split root (start:S) rate cheap:=forall s t k,reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In (w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~cleanup_step s t k /\open_round s t b j /\k<=139+j) \/cleanup_step s t k).

Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
funded_premises (set_clock(k+3)s0) 1 ->spill_transitions QG.entry_call start ->
five_split QG.entry_call start rate cheap ->read_split QG.entry_call start rate (dear*5) ->139+Qcgy.storage_cheap<=cheap ->139+create_cheap<=cheap ->
rated_split QG.entry_call start rate (dear*32) ->
(forall s t j,reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->cleanup_step s t j ->j+rate*room t<=dear*32+rate*room s) ->
QbZX.ledger_rounds QG.entry_call start call_bank cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(Qcgy.storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(potential_determined s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(more_tick 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply more_start).
assert(Run':evaluate(frame_iteration,dec_clock x)=(None,y))by(rewrite Dx;apply more_run;[exact Run|discriminate]).
assert(On:enters_loop frame_guard x=true)by(apply more_enters;[exact Act|lia]).
assert(On':enters_loop frame_guard y=true)by(apply more_enters;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)frame_loop x)by(rewrite Up;exact(reached_more 3 _ _ _ _ At)).
destruct(reached_frame_prefix _ _ (proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(funded_premises_suffice _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(frames_data s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(frames_data y t i eq_refl eq_refl)).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j2 & W2).
destruct(classic(cleanup_step(dec_clock x)y j2))as[Clean|NC2].
{ destruct(ended_frames input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(frames_determined x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(full_bank _ _ _ Pm (Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap (raised_cleanup 3 (dec_clock s)t j j2 (proj1 M) Run W Clean)). }
assert(NC:~cleanup_step(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(raised_cleanup_up 3 (dec_clock s) t (dec_clock x) j j2 (proj1 M) Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(runnable_or_cleanup _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(runnable_bit s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:guest_arenas x).
{ destruct Drops as(_ & U & P & _).
exact(consumer_arenas (set_clock(k+3)s0) x frame_loop (1+1) Mu(Qav.declaration_base _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc (b:word 8),eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,more_eval;exact Pc|].
rewrite Dx;change(frame_call_state(before_selection(more 3(dec_clock s)))pc)with(more 3(frame_call_state(before_selection(dec_clock s))pc));rewrite more_eval;exact Fetch. }
pose proof(premised_level input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',call_bank t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm (Back _ (stayed_frames _ x y l Bank Stay Fx)))|lia].
- pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',call_bank t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32 /\exists n',gas_potential t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(fetched_byte_agrees(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(fetched_byte_agrees(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(self_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(transient_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(less_potential 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(read_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(less_potential 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(stopped_round (dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror Off) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold opening_bytes in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm3 (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ apply Cheap.
assert(Poor':poor_frame(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(aligned_stack_data x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror _) eq_refl)))).
exact(Off:cold t).
Qed.
End Qc6j.

Module Qc6k.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaHa Qat1 QKD.
Import QcrE QaRp.
Import Qbxr QbBa.
Import QbJt QaIp Qcr4.
Import Qc6j QbZX.
Theorem hot_frames_from five rate cheap dear terminal middle high clean:
middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->
covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) rate middle) ->
cleanup_bound rate clean ->139+Qcgy.storage_cheap<=cheap ->139+create_cheap<=cheap ->
covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) rate five) ->five<=dear*5 ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call (set_clock k s0) rate cheap) ->covered_paid rate frame_iteration terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call (set_clock k s0) frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid rate tx_body sys (function_body guestFn_run_frames) (ledger_total cheap dear terminal tx_credit (tx_credit+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Old Fits Split Dear Done.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup (covered_both _ _ (covered_both _ _ Split Old) (covered_both _ _ Med Cl)))(covered_both _ _ (covered_both _ _ (covered_both _ _ Dear Done) tx_frames_credit)
(covered_both _ _ covered_facts(covered_later _ 3(covered_both _ _ covered_facts covered_histories)))))).
intros input ctxt s0 k ((D & (Rounds & OldRows) & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _) sys Top.
unfold start_setup in D;unfold start_facts in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(raised_premises input ctxt s0 (k+3) D Meter Checked)as Prem.
refine(ledger_run_frames _ _ call_bank cheap dear terminal rate _ _
(paid_inside rate _ _ tx_body sys frame_iteration terminal Top Row) _ _ _ _ _).
- intros s t n R;exact(Pay s t n (reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(Qc6j.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds _ Cs Cc _ _ s u n p j (reached_trans _ _ _ _ _ _ Top R)).
+ intros a b i Reach Map Has Run W;destruct(OldRows a b i Reach Map Has Run W)as[H [K|K]];split;auto;left;lia.
+ intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H [K|K]];split;auto;left;lia.
+ intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t (reached_trans _ _ _ _ _ _ Top R) Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(call_bank_data s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(full_bank _ _ _ P L)_)));lia.
Qed.
End Qc6k.

Module QdK6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qjt.
Open Scope N_scope.

Import QU.

Import QdQ.
Import Ast.
Import string.

Import panProps.
Import QT QN Qyi Qmh.

Import Qa1.
Import Qsp.


Import Qlk Qm1.
Local Opaque guest_table guestAst.


Import QkT QbrK QtQ QG1.
Local Opaque evaluate.
Lemma byte_tail {F} i n b:chunk_checked i n 1 b ->
forall (s:state 64 F) x z,has_word s i x ->has_word s n z ->
clock s<=w2n z-w2n x+clock(snd(evaluate(While (chunk_guard i n 1 false) b,s))).
Proof.
intros (Delta & Keep & Zero & Stores) s x z.
remember(w2n z-w2n x)as j eqn:J;revert s x J.
induction j as [j IH] using(well_founded_induction N.lt_wf_0).
intros s x -> X Z;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
unfold chunk_guard at 1;cbn[eval];rewrite X,Z;cbn[ValWord word_cmp];rewrite word_lo_w2n.
destruct(N.ltb_spec(w2n x)(w2n z))as[More|Done].
2:change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia.
change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s =? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(counter_effect_sound i b 1 Delta (dec_clock s) _ X)as D.
pose proof(counter_effect_sound n b 0 Keep (dec_clock s) _ Z)as K.
pose proof(source_cost_sound _ _ Zero (dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
- destruct r;cbn[effect_post]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(store_body_break _ _ _ Stores E).
- cbn[effect_post]in D,K;rewrite(proj1 WORD_ADD_0)in K.
assert(Step:w2n(x+n2w 1)%w=w2n x+1).
{ rewrite <- (n2w_w2n x) at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt z);lia]. }
specialize(IH (w2n z-w2n(x+n2w 1)%w) ltac:(rewrite Step;lia) t _ eq_refl D K).
cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma stopped_chunk {F} i n (s:state 64 F):
eval s(chunk_guard i n 8 true)=Some(ValWord(n2w 0)) ->
exists x z,has_word s i x /\has_word s n z /\ w2n z-w2n x<=7.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(increment_eval s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) := _ in c)with(negb(word_lo z (x+n2w 8)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
rewrite <-(n2w_w2n x),word_add_n2w,w2n_n2w in L.
pose proof(N.Div0.mod_le (w2n x+8) (dimword 64));lia.
Qed.
Lemma branches {F} g p q a b c (s:state 64 F):
clock s<=a+clock(snd(evaluate(p,s))) ->
(forall t,evaluate(p,s)=(None,t)->clock t<=b+clock(snd(evaluate(q,t)))) ->
clock s<=c+clock(snd(evaluate(q,s))) ->
clock s<=N.max(a+b)c+clock(snd(evaluate(Seq(If g p panLang.Skip) q,s))).
Proof.
intros A B C;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]|fs|nm fs]|];try(cbn[snd];lia).
destruct(negb _).
- destruct(evaluate(p,s))as[[r|]t]eqn:E;cbn[snd]in A|-*;[lia|specialize(B t eq_refl);lia].
- rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];lia.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((window_budget 32+window_budget 8)+(0+(7+0)))(window_budget 8+(7+0)).
Theorem thin_budget {F} d : arena_checked d ->checked_scan d ->
@arena_budget F (function_body d) thin_ticks.
Proof.
unfold arena_checked,checked_scan. destruct (recover_scan d) as [parts|]; [|contradiction].
intros [-> [wide [medium [bytes last]]]] (_ & _ & W & B & L) s D. unfold scan_program.
apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with (N.max((window_budget 32+window_budget 8)+(0+(7+0)))(window_budget 8+(7+0))).
unfold scan_suffix;apply branches.
- apply arena_seq;[exact(scan_window _ _ _ wide ltac:(lia))|exact(scan_window _ _ _ medium ltac:(lia))|exact D].
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _ (fun x y=>store_body_break _ x y (proj2(proj2(proj2 W)))) E)as[_ Stop].
apply seq_budget_at;[ unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _ (fun x y=>store_body_break _ x y (proj2(proj2(proj2 B)))) Loop)as[_ Off];destruct(stopped_chunk _ _ _ Off)as(x & z & X & Z & Few);apply seq_budget_at;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact (source_cost_sound (panLang.Return _) 0 eq_refl a). }
- apply seq_budget_at;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all: intros v Loop;destruct(while_exit _ _ _ _ (fun x y=>store_body_break _ x y (proj2(proj2(proj2 B)))) Loop)as[_ Off];
destruct(stopped_chunk _ _ _ Off)as(x & z & X & Z & Few);
apply seq_budget_at;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];
intros a _;exact (source_cost_sound (panLang.Return _) 0 eq_refl a).
Qed.
Print thin_ticks.
End QdK6.

Module Qcr5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qjt.
Open Scope N_scope.

Import QU.

Import QdQ.
Import Ast.
Import string.

Import panProps.
Import QT QN Qyi Qmh.

Import Qa1.
Import Qsp.


Import Qlk Qm1.
Local Opaque guest_table guestAst.


Import QkT QbrK QtQ QG1.
Local Opaque evaluate.
Import QbB Qq1 QaO Qhm QdK6 QcG QaF QQ QamJ QaqK.
Definition copy:=Eval vm_compute in 38+96*thin_ticks.
Definition zero:=Eval vm_compute in 36+65*thin_ticks.
Lemma copy_bound F:@priced_name F (fact "memcpy" copy).
Proof.
refine(QamJ.named "memcpy" (function_body guestFn_memcpy) _ _ _);[vm_compute;reflexivity|].
intros s r t k [_ D] E G W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj1 memory_loop_prices) W).
pose proof (thin_budget _ (proj1 checked_memory_routines) (proj1 actual_scans) s D).
change copy with(38+96*thin_ticks);lia.
Qed.
Lemma zero_bound F:@priced_name F (fact "memzero" zero).
Proof.
refine(QamJ.named "memzero" (function_body guestFn_memzero) _ _ _);[vm_compute;reflexivity|].
intros s r t k [_ D] E G W.
pose proof (reflected_loop_work statement_steps _ _ _ s k (proj2 memory_loop_prices) W).
pose proof (thin_budget _ (proj2 checked_memory_routines) (proj2 actual_scans) s D).
change zero with(36+65*thin_ticks);lia.
Qed.
Print copy.
Print zero.
End Qcr5.

Module Qcgz.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].

Definition mem_rows:=[(strlit "memcpy",Qcr5.copy);(strlit "memzero",Qcr5.zero)].
Definition fast_names:=List.map strlit ["stack_push";"op_add";"op_mul";"op_sub";"op_div";"op_sdiv";"op_mod";"op_smod";"op_addmod";"op_mulmod";"op_exp";"op_signextend";"stack_push_bool";"op_lt";"op_gt";"op_slt";"op_sgt";"op_eq";"op_iszero";"op_and";"op_or";"op_xor";"op_not";"stack_push_word";"op_byte";"op_shl";"op_shr";"op_sar";"op_clz";"extend_memory";"op_keccak";"op_pc";"op_gas";"charge_with_memory";"op_mstore";"op_mstore8";"op_mload";"op_msize";"op_mcopy";"buffer_read";"op_dup";"op_dupn";"lst_push";"log_append";"sk_make";"get_transient_storage";"op_tload";"op_address";"op_origin";"op_caller";"op_callvalue";"op_calldataload";"op_calldatasize";"copy_from_buffer";"op_calldatacopy";"op_codesize";"op_codecopy";"op_gasprice";"op_returndatasize";"op_returndatacopy";"op_basefee";"op_blobhash";"op_blockhash";"op_coinbase";"op_timestamp";"op_number";"op_gaslimit";"op_chainid";"op_prevrandao";"op_slotnum";"op_return";"op_revert"].
Definition local_names:=[(strlit "op_log",[(0,4)]);(strlit "op_push",[(0,32)])].
Definition fast_map:=List.fold_left (reached_sink sharp_loops sharp_rows 200) fast_names (given_map mem_rows).
Definition Fast f:=match normal_lookup fast_map f with Some n=>[(f,n)]|None=>[] end.
Definition fast:=Eval vm_compute in List.flat_map Fast fast_names.
Definition local_rates:=fold_rates lean_rate (known (upper_map (mem_rows++fast)) sharp_rows) sharp_loops 200 local_names account_rates.
Definition quick_price:=Eval vm_compute in match seeded_quote local_rates lean_rate (fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Print fast.
Lemma checked: is_some(seeded_quote local_rates lean_rate (fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges) quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qcgz.

Module QdK7.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges) quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdK7.

Module Qcr6.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qal4 QbqU QbZW Qb68 QRZ.
Import Qbxr Qcgx.
Import QbBa.
Import Qb69.
Import QbJt.
Import QaVd.
Import QbZX Qc6g Qc6i.
Definition five_split root (start:S) rate cheap:=forall s t k,reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->room t<=room s /\
(k+rate*room t<=cheap+rate*room s \/(exists b j,List.In (w2n b) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] /\~cleanup_step s t k /\open_round s t b j /\k<=139+j) \/cleanup_step s t k).
Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
funded_premises (set_clock(k+3)s0) 1 ->spill_transitions QG.entry_call start ->
five_split QG.entry_call start rate cheap ->read_split QG.entry_call start rate (dear*5) ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
rated_split QG.entry_call start rate (dear*32) ->
(forall s t j,reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->cleanup_step s t j ->j+rate*room t<=dear*32+rate*room s) ->
QbZX.ledger_rounds QG.entry_call start call_bank cheap dear rate.
Proof.
intros D start Prem Pay Split Five Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(potential_determined s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(more_tick 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply more_start).
assert(Run':evaluate(frame_iteration,dec_clock x)=(None,y))by(rewrite Dx;apply more_run;[exact Run|discriminate]).
assert(On:enters_loop frame_guard x=true)by(apply more_enters;[exact Act|lia]).
assert(On':enters_loop frame_guard y=true)by(apply more_enters;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)frame_loop x)by(rewrite Up;exact(reached_more 3 _ _ _ _ At)).
destruct(reached_frame_prefix _ _ (proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(funded_premises_suffice _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(frames_data s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(frames_data y t i eq_refl eq_refl)).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j2 & W2).
destruct(classic(cleanup_step(dec_clock x)y j2))as[Clean|NC2].
{ destruct(ended_frames input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(frames_determined x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(full_bank _ _ _ Pm (Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap (raised_cleanup 3 (dec_clock s)t j j2 (proj1 M) Run W Clean)). }
assert(NC:~cleanup_step(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(raised_cleanup_up 3 (dec_clock s) t (dec_clock x) j j2 (proj1 M) Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(runnable_or_cleanup _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(runnable_bit s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:guest_arenas x).
{ destruct Drops as(_ & U & P & _).
exact(consumer_arenas (set_clock(k+3)s0) x frame_loop (1+1) Mu(Qav.declaration_base _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc (b:word 8),eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,more_eval;exact Pc|].
rewrite Dx;change(frame_call_state(before_selection(more 3(dec_clock s)))pc)with(more 3(frame_call_state(before_selection(dec_clock s))pc));rewrite more_eval;exact Fetch. }
pose proof(premised_level input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',call_bank t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm (Back _ (stayed_frames _ x y l Bank Stay Fx)))|lia].
- pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',call_bank t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/((p'+98<=c+64*N.of_nat l+32 /\exists n',gas_potential t n' /\n'+98<=c) \/ (p'+5<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*5+rate*room s)) \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 16]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(fetched_byte_agrees(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=dear*5+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(fetched_byte_agrees(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(self_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;right;split;[lia|exact Self]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(transient_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(less_potential 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(read_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[exact(less_potential 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(stopped_round (dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror Off) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold opening_bytes in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm3 (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;left;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ apply Cheap.
assert(Poor':poor_frame(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(aligned_stack_data x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror _) eq_refl)))).
exact(Off:cold t).
Qed.
End Qcr6.

Module QdK8.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.


Local Opaque grow seeded_quote upper_map known fold_rates.
Import QaZ8.
Lemma leaf_given {F} root (start:state 64 F):
given_on root start (strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall (given_on root start) trie_given).
{ constructor;[refine(given_one _ _ "trie_lookup" _ _ _ (everywhere_reached _ _ _ _ (trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(upper_step_ok root start trie_given (given_map trie_given)(strlit "ws_account_leaf")
(given_env root start trie_given G) _ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root (start:state 64 F):
List.Forall (given_on root start) extras ->
rate_holds lean_rate root start (strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (rows_hold root start extras G) (loops_hold root start) 100%nat _ [] _ s fast_checked R M H (knows_none F s)).
Qed.
Import QdK7 Qbxr QbBa.
Import Qcr6.
Theorem quick_given quick_price (checked:is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges) quick_price=true):given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call (set_clock k s0) lean_rate quick_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOe.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(seeded_opcodes frame_iteration s account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges quick_price
Gm _ (is_some_eq _ _ checked) s t j (reached_root _ _) M Heap E W)).
unfold account_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ Gm)|apply loops_hold|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdK8.

Module Qc6l.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.

Import QdK8 Qcgz Qanc Qbxr QbBa.
Import Qcr6.
Lemma fast_checked:List.forallb (priced_in(normal_lookup fast_map))fast=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma checked_env {F} root (start:state 64 F) m P:
reached_env root start (normal_lookup m) ->
List.forallb (priced_in(normal_lookup m)) P=true ->
List.Forall (given_on root start) P.
Proof.
intros Env Test;apply List.Forall_forall;intros [f n] I ps p sh D.
pose proof(proj1(List.forallb_forall _ _) Test _ I)as Q;unfold priced_in in Q;cbn[fst snd]in Q.
destruct(normal_lookup m f)as[l|]eqn:L;[|discriminate];apply N.eqb_eq in Q;subst l;exact(Env f ps p sh n D L).
Qed.
Lemma fast_ok {F} root (start:state 64 F):
List.Forall (given_on root start) mem_rows -> List.Forall (given_on root start) fast.
Proof.
intros M;refine(checked_env _ _ _ _ _ fast_checked).
exact(reached_sinks_sound root start sharp_low sharp_loops low_env sharp_loops_ok sharp_rows 200 fast_names (given_map mem_rows) (sharp_rows_ok F) (given_env root start _ M)).
Qed.
Theorem quick_given quick_price (checked:is_some(seeded_quote local_rates lean_rate (fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges) quick_price=true):given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>five_split QG.entry_call (set_clock k s0) lean_rate quick_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOe.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Mem:List.Forall (given_on frame_iteration s) mem_rows).
{ constructor;[intros ps p sh D;exact(everywhere_reached _ _ _ _ (Qcr5.copy_bound _ ps p sh D))|].
constructor;[intros ps p sh D;exact(everywhere_reached _ _ _ _ (Qcr5.zero_bound _ ps p sh D))|constructor]. }
assert(FastOk:List.Forall (given_on frame_iteration s) fast)by exact(fast_ok _ _ Mem).
refine(proj2(seeded_opcodes frame_iteration s local_rates lean_rate (fast++extras) [84;85;240;245;241;242;244;250;255;49;63;59;60;71;93] live_ranges quick_price
(proj2(List.Forall_app _ _ _)(conj FastOk Gm)) _ (is_some_eq _ _ checked) s t j (reached_root _ _) M Heap E W)).
unfold local_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ (proj2(List.Forall_app _ _ _)(conj Mem FastOk)))|apply loops_hold|].
unfold account_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ Gm)|apply loops_hold|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qc6l.

Module QdK9.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.
Definition live_ranges:list rng:=[(0,0);(1,1);(2,2);(3,3);(4,4);(5,5);(6,6);(7,7);(8,8);(9,9);(10,10);(11,11);(12,12);(13,13);(14,14);(15,15);(16,16);(17,17);(18,18);(19,19);(20,20);(21,21);(22,22);(23,23);(24,24);(25,25);(26,26);(27,27);(28,28);(29,29);(30,30);(31,31);(32,32);(33,33);(34,34);(35,35);(36,36);(37,37);(38,38);(39,39);(40,40);(41,41);(42,42);(43,43);(44,44);(45,45);(46,46);(47,47);(48,48);(50,50);(51,51);(52,52);(53,53);(54,54);(55,55);(56,56);(57,57);(58,58);(61,61);(62,62);(64,64);(65,65);(66,66);(67,67);(68,68);(69,69);(70,70);(71,71);(72,72);(73,73);(74,74);(75,75);(76,76);(77,77);(78,78);(79,79);(80,80);(81,81);(82,82);(83,83);(86,86);(87,87);(88,88);(89,89);(90,90);(91,91);(92,92);(93,93);(94,94);(95,95);(96,159);(160,160);(161,161);(162,162);(163,163);(164,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:=Eval vm_compute in match seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges) quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdK9.

Module QdMg.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.


Local Opaque grow seeded_quote upper_map known fold_rates.
Import QaZ8.
Lemma leaf_given {F} root (start:state 64 F):
given_on root start (strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall (given_on root start) trie_given).
{ constructor;[refine(given_one _ _ "trie_lookup" _ _ _ (everywhere_reached _ _ _ _ (trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(upper_step_ok root start trie_given (given_map trie_given)(strlit "ws_account_leaf")
(given_env root start trie_given G) _ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root (start:state 64 F):
List.Forall (given_on root start) extras ->
rate_holds lean_rate root start (strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (rows_hold root start extras G) (loops_hold root start) 100%nat _ [] _ s fast_checked R M H (knows_none F s)).
Qed.
Import QdK9 Qbxr QbBa.
Import QbJt.
Theorem quick_given quick_price (checked:is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges) quick_price=true):given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) lean_rate quick_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOe.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(seeded_opcodes frame_iteration s account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges quick_price
Gm _ (is_some_eq _ _ checked) s t j (reached_root _ _) M Heap E W)).
unfold account_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ Gm)|apply loops_hold|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdMg.

Module Qayp.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Definition evm_tag:mlstring:=strlit "EvmErr".
Definition alive (r:option(panSem.result 64)):bool:=match r with Some(Exception tag _)=>name_eqb tag evm_tag|_=>resumes r end.
Lemma alive_resumes r:alive r=true ->resumes r=true.
Proof. destruct r as[[]|];cbn;intro H;first[exact H|reflexivity]. Qed.
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Definition alive_at s p b:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->alive r=true ->
k+C*room t<=b+C*room s /\has_heap t.
Lemma alive_paid s p b:paid_at C s p b ->alive_at s p b.
Proof.
intros P r t k E Nt W A;destruct(P r t k E Nt W)as(X & Y);pose proof(alive_resumes r A)as R;unfold owed in X;rewrite R in X;exact(conj X (Y R)).
Qed.
Lemma paid_none s t p b:evaluate(p,s)=(None,t) ->alive_at s p b ->paid_at C s p b.
Proof.
intros E P r u k E' Nt W;rewrite E in E';injection E' as <- <-;destruct(P None t k E ltac:(discriminate) W eq_refl)as(X & Y);split;[exact X|intros _;exact Y].
Qed.
Lemma alive_more s p a b:alive_at s p a ->a<=b ->alive_at s p b.
Proof. intros P L r t k E Nt W A;destruct(P r t k E Nt W A)as(X & Y);split;[lia|exact Y]. Qed.
Lemma alive_dec s key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->alive_at (set_var key v s) q n) ->alive_at s (Dec key sh e q) (statement_steps(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection E as <- <-;discriminate A].
destruct(bool_decide _)eqn:Bs;[|injection E as <- <-;discriminate A].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q v eq_refl Shp o z j B Nt J A)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(statement_steps(Dec key sh e q)+j+C*room z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma alive_seq s p q a b:alive_at s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->alive_at u q b) ->alive_at s (Seq p q) (1+(a+b)).
Proof.
intros Ps Q r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J A)as(X & Y);injection W as <-;split;[change(1+j+C*room u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J eq_refl)as(X & Y).
destruct(Q u eq_refl Y _ _ _ E Nt Hw A)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+C*room t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma alive_if s e p q n:(forall w,eval s e=Some(ValWord w) ->alive_at s (if negb(bool_decide(w=n2w 0)) then p else q) n) ->alive_at s (If e p q) (statement_steps (If e p q)+n).
Proof.
intros P r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[[[w]| |]|] eqn:G;try solve[injection E as <- <-;discriminate A].
rewrite <-?source_work_unfold in W;specialize(P w eq_refl).
destruct(bool_decide(w=n2w 0));cbn [negb] in *.
- destruct(source_work_total statement_steps q s)as[j J];rewrite J in W;injection W as <-.
destruct(P _ _ _ E Nt J A)as(X & Y);split;[lia|exact Y].
- destruct(source_work_total statement_steps p s)as[j J];rewrite J in W;injection W as <-.
destruct(P _ _ _ E Nt J A)as(X & Y);split;[lia|exact Y].
Qed.
Lemma alive_bind s key sh f args q a b:mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->alive_at (set_locals ls (dec_clock s)) body a) ->
(forall en,child_run (DecCall key sh f args q) s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->alive_at en q b) ->
alive_at s (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+b)).
Proof.
intros M P Q r t k E good W A.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;discriminate A].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;discriminate A].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection E as <- <-;first[discriminate A|
destruct(Bd _ _ _ B Good J A)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X;injection W as <-;split;[change(room(empty_locals z))with(room z);nia|exact Y]]].
destruct(Bd _ _ _ B Good J eq_refl)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
destruct (andb _ _) eqn:Sh;[|injection E as <- <-;discriminate A].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;injection E as <- <-;
destruct(Q entry ltac:(eapply continuation_run;eassumption) Mz Y ltac:(intros x Dx;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) o2 y h Qe good Hw A) as (X2 & Y2);
change(room entry)with(room z)in X2 end.
injection W as <-;split;[lazymatch goal with |-_+C*room ?w<=_=>change(room w)with(room y) end;nia|exact Y2].
Qed.
 
Lemma alive_bind_flat gap s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qf4.work_at (set_locals ls (dec_clock s)) body a) ->floor_ok (DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z<=room s ->room z+gap<=room s) ->
(forall en,child_run (DecCall key sh f args q) s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->alive_at en q b) ->
alive_at s (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W A.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(floor_room _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn [evaluate_body] in E,D0.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;discriminate A].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;discriminate A].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ Bd M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection E as <- <-;first[discriminate A|
injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);injection W as <-;split;[nia|exact Y]]].
destruct (andb _ _) eqn:Sh;[|injection E as <- <-;discriminate A].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn [evaluate_body] in D0;injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd U)as Lt.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;injection E as <- <-;
destruct(Q entry ltac:(eapply continuation_run;eassumption) Mz Y ltac:(intros x Dx;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) o2 y h Qe good Hw A) as (X2 & Y2);
change(room entry)with(room z)in X2 end.
injection W as <-;split;[lazymatch goal with |-_+C*room ?w<=_=>change(room w)with(room y) end;clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
Lemma alive_call s kind f args a b:mapped s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->alive_at (set_locals ls (dec_clock s)) body a) ->writes_other_heap(panLang.Call kind f args)=true ->
(forall dst tag key h,kind=Some(dst,Some(tag,(key,h))) ->tag=evm_tag) ->
(forall dst tag key h en,kind=Some(dst,Some(tag,(key,h))) ->child_run (panLang.Call kind f args) s h en ->mapped en ->has_heap en ->alive_at en h b) ->
alive_at s (panLang.Call kind f args) (statement_steps (panLang.Call kind f args)+(a+b)).
Proof.
intros M P Pure Tg Hd r t k E good W A.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;discriminate A].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection E as <- <-;discriminate A].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W,E;
try solve [injection E as <- <-;discriminate A].
- destruct(Bd _ _ _ B Good J eq_refl)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert(W0:Some(statement_steps(panLang.Call kind f args)+(j+0))=Some k)by(destruct kind as[[? [[? [? ?]]|]]|];exact W);rewrite N.add_0_r in W0;injection W0 as <-;clear W.
destruct(negb _) in E;[injection E as <- <-;discriminate A|].
destruct kind as[[[[kd key]|] h]|];try solve[injection E as <- <-;split;[lazymatch goal with |-_+C*room ?w<=_=>change(room w)with(room z) end;nia|exact Y]].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|discriminate A].
destruct Y as(low & Al);destruct kd.
+ split;[lazymatch goal with |-_+C*room ?w<=_=>change(room w)with(room z) end;nia|exists low;exact Al].
+ assert(Ne:key<>strlit "heap_ptr").
{ unfold writes_other_heap in Pure;cbn [keeps_key] in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn [destination_ok] in D;apply bool_decide_spec in D;congruence. }
destruct(room_pointer low z Al)as(hp & Hp & Rz).
lazymatch goal with |-_+C*room ?u<=_ /\ _=>assert(Au:allocated_through(w2n hp)(globals u))by
(destruct Hp as(h0 & H0 & B0);exists h0;split;[change(FLOOKUP(globals z |+ (key,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);
pose proof(room_floor _ u Au)as Ru end.
split;[nia|eexists;exact Au].
- destruct kind as[[dst [[label [binding handler]]|]]|];cbn beta iota in W,E;
try solve[injection E as <- <-;destruct(Bd _ _ _ B Good J A)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X;injection W as <-;split;[change(room(empty_locals z))with(room z);nia|exact Y]].
pose proof(Tg _ _ _ _ eq_refl)as T0;subst label.
destruct(bool_decide(eid=evm_tag)) eqn:Tag;[apply bool_decide_spec in Tag;subst eid|
injection E as <- <-;destruct(Bd _ _ _ B Good J A)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X;injection W as <-;split;[change(room(empty_locals z))with(room z);nia|exact Y]].
destruct(Bd _ _ _ B Good J eq_refl)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
destruct(FLOOKUP(eshapes s)evm_tag) as [shape|] eqn:Sh;[|injection E as <- <-;discriminate A].
destruct(_ && _)%bool eqn:Hv in E;rewrite Hv in W;[|injection E as <- <-;discriminate A].
apply andb_true_iff in Hv as [T1 V];apply bool_decide_spec in T1.
rewrite <-?source_work_unfold in W.
lazymatch type of E with evaluate(_,?entry)=_=>
destruct (source_work_total statement_steps handler entry) as [h Hw];
destruct(Hd _ _ _ _ entry eq_refl (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V) Mz Y _ _ h E good Hw A) as (X2 & Y2);
change(room entry)with(room z)in X2;
change(source_work statement_steps handler entry)with(source_work statement_steps handler entry)in W;rewrite Hw in W end.
injection W as <-;split;[nia|exact Y2].
Qed.
Lemma alive_copy s p q a b:mapped s ->has_heap s ->floor_ok p=true ->Qf4.work_at s p a ->
(forall u,evaluate(p,s)=(None,u) ->room u+1<=room s) ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->alive_at u q b) ->alive_at s (Seq p q) (1+(a+(b-C))).
Proof.
intros M H Ok P Less Q r t k E Nt W A;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(P _ _ _ L Nt J)as Le;injection W as <-.
destruct(floor_room p s u _ Ok M H L (alive_resumes _ A))as(U & Y);split;[change(1+j+C*room u<=1+(a+(b-C))+C*room s);nia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ L ltac:(discriminate) J)as X.
destruct(floor_room p s u _ Ok M H L eq_refl)as(_ & Hu);pose proof(Less u eq_refl)as Lt.
destruct(Q u eq_refl Hu _ _ _ E Nt Hw A)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+C*room t<=1+(a+(b-C))+C*room s);nia|exact Y2].
Qed.
Lemma alive_flat s p b:floor_ok p=true ->mapped s ->has_heap s ->Qf4.work_at s p b ->alive_at s p b.
Proof. intros Ok M H B;exact(alive_paid _ _ _(at_flat C s p b Ok M H B)). Qed.
Lemma alive_raise s tag e:name_eqb tag evm_tag=false ->alive_at s (panLang.Raise tag e) 0.
Proof.
intros Ne r t k E Nt W A;exfalso;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as <- <-;first[discriminate A|cbn in A;congruence].
Qed.
End Rules.
End Qayp.

Module Qcr7.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qal4 QbqU QbZW Qb68 QRZ.
Import Qbxr Qcgx.
Import QbBa.
Import Qb69.
Import QbJt.
Import QaVd.
Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
funded_premises (set_clock(k+3)s0) 1 ->spill_transitions QG.entry_call start ->
read_split QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
rated_split QG.entry_call start rate (dear*32) ->
(forall s t j,reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->cleanup_step s t j ->j+rate*room t<=dear*32+rate*room s) ->
QaVd.ledger_rounds QG.entry_call start call_bank cheap dear rate.
Proof.
intros D start Prem Pay Split Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m & Pm & Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' & l & bal & Pot' & Fs & Bound & Status & ->);pose proof(potential_determined s _ _ Pot' Pot)as ->.
pose proof Act as(v & G & NZ).
assert(Iter:reached QG.entry_call start frame_iteration(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room & Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(more_tick 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply more_start).
assert(Run':evaluate(frame_iteration,dec_clock x)=(None,y))by(rewrite Dx;apply more_run;[exact Run|discriminate]).
assert(On:enters_loop frame_guard x=true)by(apply more_enters;[exact Act|lia]).
assert(On':enters_loop frame_guard y=true)by(apply more_enters;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)frame_loop x)by(rewrite Up;exact(reached_more 3 _ _ _ _ At)).
destruct(reached_frame_prefix _ _ (proj1 Mu)Rise)as(top & Top & Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter & Bank).
pose proof(funded_premises_suffice _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(frames_data s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(frames_data y t i eq_refl eq_refl)).
destruct(source_work_total statement_steps frame_iteration(dec_clock x))as(j2 & W2).
destruct(classic(cleanup_step(dec_clock x)y j2))as[Clean|NC2].
{ destruct(ended_frames input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' & Fa & Fb).
pose proof(frames_determined x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(full_bank _ _ _ Pm (Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap (raised_cleanup 3 (dec_clock s)t j j2 (proj1 M) Run W Clean)). }
assert(NC:~cleanup_step(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(raised_cleanup_up 3 (dec_clock s) t (dec_clock x) j j2 (proj1 M) Run Clean W2 Dx)as Q;rewrite <-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev & rec & tail & E & R & _).
destruct(runnable_or_cleanup _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(runnable_bit s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:guest_arenas x).
{ destruct Drops as(_ & U & P & _).
exact(consumer_arenas (set_clock(k+3)s0) x frame_loop (1+1) Mu(Qav.declaration_base _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc (b:word 8),eval(dec_clock s)(gas_load(strlit "ev")0)=Some pc ->eval(frame_call_state(before_selection(dec_clock s))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc /\eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,more_eval;exact Pc|].
rewrite Dx;change(frame_call_state(before_selection(more 3(dec_clock s)))pc)with(more 3(frame_call_state(before_selection(dec_clock s))pc));rewrite more_eval;exact Fetch. }
pose proof(premised_level input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',call_bank t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_ & m2 & l' & Fa & Fb & Pm2 & Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm (Back _ (stayed_frames _ x y l Bank Stay Fx)))|lia].
- pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',call_bank t p' /\((p'<=c+64*N.of_nat l+32 /\j+rate*room t<=cheap+rate*room s) \/(p'+98<=c+64*N.of_nat l+32 /\exists n',gas_potential t n' /\n'+98<=c) \/(p'+32<=c+64*N.of_nat l+32 /\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b & i & In & _ & Op & Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' & Op & Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[first [solve[right;symmetry in H;auto 10]|left;cbn[List.In];tauto]|]);contradiction. }
pose proof Op as(pc & Pc & Fetch & I).
destruct(Bytes pc b Pc Fetch)as(Pc2 & Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] -> j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_ & [A|[(b2 & ii & I2 & _ & (p2 & P2 & F2 & _) & _)|Bad]]);[exact A| |contradiction].
pose proof(fetched_byte_agrees(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Kill|[In2|[Which|Which]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ destruct(read_round input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia) Bank Meter (more_potential 3 s c Pot) W2 NC2 Read Pc2 Fetch2)as[(m3 & Pm3 & Deep)|Off].
* exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[exact(less_potential 3 t m3 Pm3)|lia]]].
* exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror (Off:cold t)) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(stopped_round (dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror Off) eq_refl)))).
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold opening_bytes in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3 & Pm3 & Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3 & b3 & (Pc3 & Fetch3) & Mem) & _)].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ Pm3 (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ exfalso;pose proof(fetched_byte_agrees(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold opening_bytes in Mem;cbn[List.In] in In2,Mem;lia.
- destruct(created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|Poor]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(less_potential 3 t m3 Pm3)]|lia]]].
+ apply Cheap.
assert(Poor':poor_frame(dec_clock s)).
{ destruct Poor as(ev & rec & Al & Fr & Gap & Few);exists ev,rec.
exact(conj(aligned_stack_data x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(more_potential 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay & m3 & Pm3 & Deep)|[(m3 & l' & Fa & Fb & Pm3 & Deep)|(Stay & Off)]].
+ exists(m3+64*N.of_nat l+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ (stayed_frames _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+ pose proof(frames_determined x _ _ Fx Fa)as <-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(full_bank _ _ _ (less_potential 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+ exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _ (stayed_frames _ x y l Bank Stay Fx))(conj (N.le_0_l _) (conj (or_intror _) eq_refl)))).
exact(Off:cold t).
Qed.
End Qcr7.

Module Qbbo.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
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
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaHa Qat1 QKD.
Import QcrE QaRp.
Import Qbxr QbBa.
Import QbJt QaIp Qcr4.
Import Qcr7 QaVd.
Theorem hot_frames_from rate cheap dear terminal middle high clean:
middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->
covered_starts(fun _ _ s0 k=>rated_split QG.entry_call (set_clock k s0) rate middle) ->
cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+create_cheap<=cheap ->
covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) rate cheap) ->covered_paid rate frame_iteration terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call (set_clock k s0) frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->mapped s ->has_heap s ->paid_at rate s frame_iteration high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid rate tx_body sys (function_body guestFn_run_frames) (ledger_total cheap dear terminal tx_credit (tx_credit+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ covered_setup (covered_both _ _ Split (covered_both _ _ Med Cl)))(covered_both _ _ (covered_both _ _ (covered_both _ _ Dear Done) tx_frames_credit)
(covered_both _ _ covered_facts(covered_later _ 3(covered_both _ _ covered_facts covered_histories)))))).
intros input ctxt s0 k ((D & Rounds & Medium & Clean) & ((Row & Fin) & Fund) & Facts & Late & Meter & _) sys Top.
unfold start_setup in D;unfold start_facts in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(raised_premises input ctxt s0 (k+3) D Meter Checked)as Prem.
refine(ledger_run_frames _ _ call_bank cheap dear terminal rate _ _
(paid_inside rate _ _ tx_body sys frame_iteration terminal Top Row) _ _ _ _ _).
- intros s t n R;exact(Pay s t n (reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(Qcr7.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j (reached_trans _ _ _ _ _ _ Top R)).
+ intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H [K|K]];split;auto;left;lia.
+ intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t (reached_trans _ _ _ _ _ _ Top R) Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(call_bank_data s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n & q & G & B & (m & l & P & L & ->) & Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(full_bank _ _ _ P L)_)));lia.
Qed.
End Qbbo.

Module Qa9J.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked: is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges) quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qa9J.

Module Qbbp.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Open Scope N_scope.
Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import words.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Local Opaque evaluate guest_table guestAst evaluate_decls seeded_quote upper_map walk.
Import QaA1.



Import Qauh.
Import QaF7.


Local Opaque grow seeded_quote upper_map known fold_rates.
Import QaZ8.
Lemma leaf_given {F} root (start:state 64 F):
given_on root start (strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall (given_on root start) trie_given).
{ constructor;[refine(given_one _ _ "trie_lookup" _ _ _ (everywhere_reached _ _ _ _ (trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(upper_step_ok root start trie_given (given_map trie_given)(strlit "ws_account_leaf")
(given_env root start trie_given G) _ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root (start:state 64 F):
List.Forall (given_on root start) extras ->
rate_holds lean_rate root start (strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (rows_hold root start extras G) (loops_hold root start) 100%nat _ [] _ s fast_checked R M H (knows_none F s)).
Qed.
Import Qa9J Qbxr QbBa.
Import QbJt.
Theorem quick_given quick_price (checked:is_some(seeded_quote account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges) quick_price=true):given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call (set_clock k s0) lean_rate quick_price).
Proof.
intro G;refine(covered_map _ _ _ (covered_both _ _ G (covered_both _ _ all_marked done_pairs_hold)));intros input ctxt s0 k (H & Site & Ready) s t j At M Heap E W.
assert(Gm:List.Forall (given_on frame_iteration s) extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(given_one _ _ "destroy_storage" _ _ _ (Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(given_one _ _ "calculate_blob_gas_price" _ _ _ (everywhere_reached _ _ _ _ (QbOe.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(seeded_opcodes frame_iteration s account_rates lean_rate extras [84;85;240;245;241;242;244;250;255;49;63;59;60] live_ranges quick_price
Gm _ (is_some_eq _ _ checked) s t j (reached_root _ _) M Heap E W)).
unfold account_rates;apply fold_rates_ok;[exact(rows_hold _ _ _ Gm)|apply loops_hold|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _ (pre_entry _ _ _ (run_precompile_paid _ _ (H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qbbp.

Module Qa1m.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Import QadD QaiS QaHJ QaM0 Qa1k Qa2z QaV9 QaSq Qa3K.
Import QatG QaVa Qa7S Qcgm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition top_known (vs:list (panSem.v 64)) (w:world):Prop:=exists t,0<w2n t /\w2n t<2^32 /\top_digit vs w t.
Theorem quick_all F:@spec_ok F (strlit "divmnu") (tracked top_known quick_long (fun _ _ _ _=>True)).
Proof.
intros ps body sh Decl s w vs kx kr M W L Sh ((t & P & U & X) & Hx & Hr).
exact(quick_spec F t P U ps body sh Decl s w vs kx kr M W L Sh (conj X (conj Hx Hr))).
Qed.
Definition clearing (E:env) m top base (t:word 64) n (l:env) (w:world) (a:N):Prop:=
exists i,i<=m /\l=upd (strlit "i") (ValWord (n2w i)) E /\a+60*(m-i)<=top /\wg w (strlit "u256_ws")=Some(ValWord base) /\digit_at w (area base 560) (n-1)=t.
Definition quick_divmod_table:specs:=[(strlit "u256_to_digits",tracked put_args 200 put_result);(strlit "digits_len",tracked word_pair 1000 counted);
(strlit "divmnu",tracked top_known quick_long (fun _ _ _ _=>True));(strlit "digits_to_u256",cost_only 44)].
Lemma quick_divmod_table_ok F:@specs_ok F quick_divmod_table.
Proof.
apply specs_cons;[apply put_spec|apply specs_cons;[apply count_spec|apply specs_cons;[apply quick_all|apply specs_cons;[|apply specs_nil]]]].
apply (fixed_low F _ 44 44 _ _ _ words_decl);[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Definition quick_divmod:N:=quick_long+20000.
Ltac fin2 Hx:=try(apply Hx;unfold after,quick_divmod,quick_long,quick_round in *;lia).
Ltac enter2 Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin2 Hx|reduce;split;intro G].
Theorem quick_divmod_spec F:@spec_ok F (strlit "digits_divmod") (tracked divmod_args quick_divmod (fun _ _ _ _=>True)).
Proof.
apply(body_ok F quick_divmod_table 40 _ _ _ _ _ (quick_divmod_table_ok F) divmod_decl eq_refl).
intros vs w kx kr Sh (Few & Hx & Hr).
destruct vs as [|[[u]|?|? ?] [|[[m]|?|? ?] [|x [|? ?]]]];try discriminate Sh;try contradiction Few;clear Sh;destruct Few as (Mx & Nz).
destruct x as [?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try solve[exfalso;exact Nz];cbn [four] in Nz.
assert(Hr':forall v w' k,k<=quick_divmod ->kr v w' k) by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
unfold guestFn_digits_divmod,quick_divmod_table;cbn [function_body body].
lwalk;fin2 Hx.
- vm_compute;discriminate.
- exact Mx.
- match goal with X1:wg w _=Some ?a,X2:wg w _=Some ?b,X3:wg w _=Some ?c |- _=>rewrite X1 in X2,X3;injection X2 as <-;injection X3 as <-;rename X1 into Glob end.
match goal with G0:wg w _=Some(panSem.Val(Word ?a)) |- _=>rename a into bb end.
match goal with P:put_result _ _ _ ?w1,C:counted [_;panSem.Val (Word (n2w 8))] ?w1 (panSem.Val (Word ?x)) ?w2,D:counted [_;panSem.Val (Word m)] ?w2 (panSem.Val (Word ?y)) ?w3 |- _=>
assert(X:exists n mm,x=n2w n /\y=n2w mm /\0<n /\n<=8 /\mm<=16 /\w3=w1 /\wg w1=wg w /\0<w2n(digit_at w1 (area bb 560)(n-1)) /\w2n(digit_at w1 (area bb 560)(n-1))<2^32);
[|clear P C D;destruct X as (n & mm & -> & -> & N1 & N8 & M16 & -> & Gw & T0 & T1);clear Nz] end.
{ match goal with P:put_result _ _ _ _,C:counted [_;panSem.Val (Word (n2w 8))] _ _ _,D:counted [_;panSem.Val (Word m)] _ _ _ |- _=>
destruct P as (Gp & Lp & Z);destruct C as (-> & r1 & R1 & L1 & Z1 & T1);destruct D as (-> & r2 & R2 & L2 & _) end.
injection R1 as ->;injection R2 as ->;change (w2n (n2w 8:word 64)) with 8 in *.
assert(0<r1)by(destruct(N.eq_dec r1 0) as [E|];[|lia];exfalso;exact(Nz (Z (Z1 E)))).
exists r1,r2;split;[reflexivity|split;[reflexivity|split;[assumption|split;[exact L1|split;[lia|split;[reflexivity|split;[exact Gp|split;[|apply Lp;lia]]]]]]]].
apply N.neq_0_lt_0;intro E;apply(T1 ltac:(assumption));apply word_eq_w2n;exact E. }
match goal with T0:0<w2n(digit_at ?w1 _ (n-1)) |- _=>rename w1 into W;rewrite <-Gw in Glob;remember(digit_at W (area bb 560)(n-1))as t eqn:Et;symmetry in Et end.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (clearing l 16 5000 bb t n)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Glob|exact Et]]]]. }
intros l u4 e (i & Li & -> & Pay & Gu & Tu);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|split;[exact Gu|]]]].
match goal with |- digit_at (stored _ _ ?c) _ _=t=>change(digit_at (stored u4 (cell(area bb 216)i)c)(area bb 560)(n-1)=t) end;rewrite store_other by(apply cells_distinct;lia);exact Tu. }
clear G;lwalk;fin2 Hx;[apply Hr;unfold after,quick_divmod,quick_long,quick_round in *;lia|].
match goal with L:(if word_cmp Lower (n2w mm) (n2w n) then _ else _)=n2w 0 |- _=>apply word_test_not in L;cbn [word_cmp] in L;rewrite lower_iff in L;apply N.ltb_ge in L;rewrite !small_word in L by(unfold wrap;lia);rename L into NM end.
match goal with |- goes _ _ (While _ _) ?l _ ?a _ _ _ _=>apply(open_loop (clearing l 8 8000 bb t n)) end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Gu|exact Tu]]]]. }
clear Pay e;intros l u5 e (i2 & Li2 & -> & Pay & Gu5 & Tu5);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|split;[exact Gu5|]]]].
match goal with |- digit_at (stored _ _ ?c) _ _=t=>change(digit_at (stored u5 (cell(area bb 352)i2)c)(area bb 560)(n-1)=t) end;rewrite store_other by(apply cells_distinct;lia);exact Tu5. }
clear G;lwalk;fin2 Hx;[|apply Hr;unfold after,quick_divmod,quick_long,quick_round in *;lia].
exists t;split;[exact T0|split;[exact T1|split]].
+ rewrite !small_word by(unfold wrap;lia);split;[exact N1|split;[exact NM|exact M16]].
+ exists bb;split;[exact Gu5|split;[reflexivity|rewrite small_word by(unfold wrap;lia);exact Tu5]].
Qed.

 
Definition quick_word_table:specs:=[(strlit "u256_lt",tracked (fun _ _=>True) 65 (fun vs _ _ _=>[quad;quad]=List.map (shape_of (a:=64)) vs));(strlit "udivmod",cost_only 2297);
(strlit "u256_to_digits",cost_only 200);(strlit "digits_divmod",tracked divmod_args quick_divmod (fun _ _ _ _=>True));(strlit "digits_to_u256",cost_only 44)].
Lemma quick_word_table_ok F:@specs_ok F quick_word_table.
Proof.
apply specs_cons;[apply(shape_known F _ _ _ _ _ lt_decl);apply(@attempt_fixed_sound F _ _ _ _ _ lt_decl);vm_compute;reflexivity|].
apply specs_cons;[apply (fixed_low F _ 2297 2297 _ _ _ small_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_cons;[apply quick_divmod_spec|apply specs_cons;[|apply specs_nil]]].
- eapply (fixed_low F _ 200 _ _ _ _ put_decl);[vm_compute;reflexivity|vm_compute;discriminate].
- apply (fixed_low F _ 44 44 _ _ _ words_decl);[vm_compute;reflexivity|vm_compute;discriminate].
Qed.
Definition quick_word:N:=quick_divmod+20000.
Ltac unknown_field:=match goal with |- match ?x with _=>_ end=>
let rec go t:=lazymatch t with match ?y with _=>_ end=>go y|EL _ _=>destruct t as [[?]|?|? ?];cbv iota beta end in go x end.
Ltac wide:=match goal with |-context[wordLang.word_op ?o (?a::?r)]=>let v:=eval cbn in (wordLang.word_op o (a::r)) in change (wordLang.word_op o (a::r)) with v;cbv iota beta end.
Ltac wwalk:=repeat first[progress lwalk|unknown_field|wide].
Ltac fin3 H:=try(apply H;unfold after,quick_word,quick_divmod,quick_long,quick_round in *;lia).
Theorem quick_word_work F:@fine_budget F statement_steps (function_body guestFn_u256_divmod) quick_word.
Proof.
refine(goes_budget F quick_word_table 40 _ [strlit "a";strlit "b"] _ (quick_word_table_ok F) _).
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=quick_word);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=quick_word).
assert(Hx:forall k,k<=quick_word ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=quick_word ->kr v w' k) by(intros ? ? k H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=quick_word) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
destruct(classic ([quad;quad]=List.map (shape_of (a:=64)) [a;b])) as [Good|Bad].
- injection Good as A B;destruct(quad_words a A) as (a0 & a1 & a2 & a3 & ->);destruct(quad_words b B) as (b0 & b1 & b2 & b3 & ->);clear A B.
unfold guestFn_u256_divmod,quick_word_table;cbn [function_body body].
wwalk;fin3 Hx;fin3 Hr.
split;[vm_compute;discriminate|intros (-> & -> & -> & ->)].
match goal with E:(if word_cmp Equal (word_or (n2w 0) _) _ then _ else _)=n2w 0 |- _=>vm_compute in E;discriminate E end.
- unfold guestFn_u256_divmod,quick_word_table;cbn [function_body body].
wwalk;fin3 Hx;fin3 Hr;try contradiction.
Qed.
Definition quick_quotient:N:=quick_word+100.
Theorem quick_quotient_work F:@fine_budget F statement_steps (function_body guestFn_u256_div) quick_quotient.
Proof.
refine(goes_budget F [(strlit "u256_divmod",cost_only quick_word)] 40 _ [strlit "a";strlit "b"] _ _ _).
{ apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ both_decl (quick_word_work F))|apply specs_nil]. }
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_div;cbn [function_body body].
wwalk;unfold after,quick_quotient in *;try lia.
Qed.
Print quick_divmod. Eval vm_compute in(quick_divmod,quick_word,quick_quotient).
End Qa1m.

Module QaDF.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import Qyi Qhx Qhg Qa1 QL3 QJU Q3Q Q3G Qjh.
Import QadD QaiS QaHJ QaM0 Qa1k Qa2z QaV9 QaSq Qa3K.
Import QatG QaVa Qa7S Qcgm QbNO Qa1m.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition quick_shaped:spec:=fun vs w kx kr=>(forall k,k<=quick_divmod ->kx k) /\([One;One;quad]=List.map (shape_of (a:=64)) vs ->tracked divmod_args quick_divmod (fun _ _ _ _=>True) vs w kx kr).
Lemma quick_shaped_ok F:@spec_ok F (strlit "digits_divmod") quick_shaped.
Proof.
intros ps body sh D s w vs kx kr M W L Sh (_ & H);refine(quick_divmod_spec F ps body sh D s w vs kx kr M W L Sh (H _)).
pose proof divmod_decl as E;unfold decl_of in E;rewrite E in D;injection D as <- _ _;exact Sh.
Qed.
Definition quick_mod:N:=quick_word+100.
Theorem quick_mod_work F:@fine_budget F statement_steps (function_body guestFn_u256_mod) quick_mod.
Proof.
refine(goes_budget F [(strlit "u256_divmod",cost_only quick_word)] 40 _ [strlit "a";strlit "b"] _ _ _).
{ apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ both_decl (quick_word_work F))|apply specs_nil]. }
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
unfold guestFn_u256_mod;cbn [function_body body].
wwalk;unfold after,quick_mod in *;try lia.
Qed.
Definition quick_mod_table:specs:=[(strlit "digits_divmod",quick_shaped);(strlit "u256_mod",cost_only quick_mod);(strlit "u256_to_digits",cost_only 200);
(strlit "mul64x64",cost_only 200);(strlit "u256_mul_full",cost_only 5000);(strlit "u256_add_carry",cost_only 500)].
Lemma quick_mod_table_ok F:@specs_ok F quick_mod_table.
Proof.
apply specs_cons;[apply quick_shaped_ok|apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ mod_decl (quick_mod_work F))|]].
apply specs_cons;[eapply (fixed_low F _ 200 _ _ _ _ put_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply (fixed_low F _ _ _ _ _ _ product_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply (fixed_low F _ _ _ _ _ _ full_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[eapply (fixed_low F _ _ _ _ _ _ carry_decl);[vm_compute;reflexivity|vm_compute;discriminate]|apply specs_nil].
Qed.
Definition quick_remainder:N:=quick_mod+20000.
Ltac fin4 H:=try(apply H;unfold after,quick_remainder,quick_mod,quick_word,quick_divmod,quick_long,quick_round in *;lia).
Lemma third_quad (x y z:panSem.v 64):[One;One;quad]=List.map (shape_of (a:=64)) [x;y;z] ->quad=shape_of z.
Proof. intro S;cbn [List.map] in S;exact(f_equal (fun l=>match l with [_;_;q]=>q|_=>One end) S). Qed.
Lemma nonzero_quad (a b c d:word 64):(if word_cmp Equal (word_or a (word_or b (word_or c (word_or d (n2w 0))))) (n2w 0) then n2w 1 else n2w 0:word 64)=n2w 0 ->~(a=n2w 0 /\b=n2w 0 /\c=n2w 0 /\d=n2w 0).
Proof. intros E (-> & -> & -> & ->);vm_compute in E;discriminate E. Qed.
Ltac nonzero:=match goal with |- four (panSem.RStruct [panSem.Val (Word ?a);_;_;_]) _=>match goal with E:(if word_cmp Equal (word_or a (word_or ?b (word_or ?c (word_or ?d _)))) _ then _ else _)=_ |- _=>exact(nonzero_quad a b c d E) end end.
Ltac modulus:=match goal with
|Bad:quad<>_ |- quick_shaped _ _ _ _=>split;[|let S:=fresh "Shp" in intro S;exfalso;exact(Bad (third_quad _ _ _ S))]
| |- quick_shaped _ _ _ _=>split;[|intros _;split;[split;[vm_compute;discriminate|]|split]] end.
Theorem quick_mulmod_work F:@fine_budget F statement_steps (function_body guestFn_u256_mulmod) quick_remainder.
Proof.
refine(goes_budget F quick_mod_table 40 _ [strlit "a";strlit "b";strlit "m"] _ (quick_mod_table_ok F) _).
intros vs w L;destruct vs as [|a [|b [|m [|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=quick_remainder);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=quick_remainder).
assert(Hx:forall k,k<=quick_remainder ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=quick_remainder ->kr v w' k) by(intros ? ? k H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=quick_remainder) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_mulmod,quick_mod_table;cbn [function_body body].
destruct(classic (quad=shape_of m)) as [Good|Bad];[destruct(quad_words m Good) as (m0 & m1 & m2 & m3 & ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Theorem quick_addmod_work F:@fine_budget F statement_steps (function_body guestFn_u256_addmod) quick_remainder.
Proof.
refine(goes_budget F quick_mod_table 40 _ [strlit "a";strlit "b";strlit "m"] _ (quick_mod_table_ok F) _).
intros vs w L;destruct vs as [|a [|b [|m [|? ?]]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=quick_remainder);set(kr:=fun (_:panSem.v 64) (_:world) (k:N)=>k<=quick_remainder).
assert(Hx:forall k,k<=quick_remainder ->kx k) by(intros k H;exact H).
assert(Hr:forall v w' k,k<=quick_remainder ->kr v w' k) by(intros ? ? k H;exact H).
change (fun (_:env) (_:world) (k:N)=>k<=quick_remainder) with (fun (_:env) (_:world)=>kx).
clearbody kx kr.
unfold guestFn_u256_addmod,quick_mod_table;cbn [function_body body].
destruct(classic (quad=shape_of m)) as [Good|Bad];[destruct(quad_words m Good) as (m0 & m1 & m2 & m3 & ->);clear Good|].
all:repeat first[progress wwalk|modulus];fin4 Hx;fin4 Hr.
all:nonzero.
Qed.
Definition quick_field:N:=quick_remainder+100.
Theorem quick_field_work F:@fine_budget F statement_steps (function_body guestFn_fn_mul) quick_field.
Proof.
refine(goes_budget F [(strlit "u256_mulmod",cost_only quick_remainder)] 40 _ [strlit "a";strlit "b"] _ _ _).
{ apply specs_cons;[exact(cost_only_ok F _ _ _ _ _ mulmod_decl (quick_mulmod_work F))|apply specs_nil]. }
intros vs w L;destruct vs as [|a [|b [|? ?]]];try discriminate L;clear L.
unfold guestFn_fn_mul;cbn [function_body body].
wwalk;unfold after,quick_field in *;try lia.
Qed.
Eval vm_compute in(quick_mod,quick_remainder,quick_field).
End QaDF.

Module Qa2B.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ QcG.
Import QkT QFo QuS QFB.
Import QsF QL3.


Import QbNN QL3 QaHI.
Import QaV5.
Import QYt QaM QJ QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import Base.
Import words.
Import option.
Import panSem.
Import Qjt.
Import QU.
Import QdQ.
Import panProps.
Import QT QN Qyi Qmh.
Import Qa1.
Import Qsp.
Import Qlk Qm1 Qhm.
Import Qa2C QQ Qalz Qa0.
Import QaTu QG.
Import HostMemory.
Import Qagy.
Import ffi.
Import semanticsProps.

Import QaF QbB QtE.
Import Qak.
Import QgB.

Import QgF QaO Qft.
Import QbOl QDu QUN Qa3O Qhx QcG.
Import Qyj QdG QL3 Q8M.
Import QXQ Q5H Qal2 Q5g QMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Definition bin_at (f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|asm.Xor=>5 end.
Definition cmp_at (f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|asm.Less=>3|asm.Test=>4|asm.NotEqual=>5|asm.NotLower=>6|asm.NotLess=>7|asm.NotTest=>8 end.
Definition shift_at (f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|ast.Asr=>3|ast.Ror=>4 end.
Fixpoint esame (a b:exp 64):bool:=match a,b with
|panLang.Const c,panLang.Const d=>w2n c=?w2n d
|Var Local x,Var Local y=>name_eqb x y
|panLang.Load One e,panLang.Load One f=>esame e f
|LoadByte e,LoadByte f=>esame e f
|Op f l,Op g m=>andb(bin_at f=?bin_at g)((fix go l m:=match l,m with [] ,[]=>true|p::t,q::u=>andb(esame p q)(go t u)|_,_=>false end)l m)
|Panop f l,Panop g m=>(fix go l m:=match l,m with [],[]=>true|p::t,q::u=>andb(esame p q)(go t u)|_,_=>false end)l m
|Cmp f p q,Cmp g r s=>andb(cmp_at f=?cmp_at g)(andb(esame p r)(esame q s))
|panLang.Shift f p q,panLang.Shift g r s=>andb(shift_at f=?shift_at g)(andb(esame p r)(esame q s))
|_,_=>false end.
Fixpoint psame (a b:prog 64):bool:=match a,b with
|panLang.Skip,panLang.Skip=>true
|panLang.Break,panLang.Break=>true
|Assign Local x e,Assign Local y f=>andb(name_eqb x y)(esame e f)
|Dec x One e p,Dec y One f q=>andb(name_eqb x y)(andb(esame e f)(psame p q))
|Seq p q,Seq r s=>andb(psame p r)(psame q s)
|If e p q,If f r s=>andb(esame e f)(andb(psame p r)(psame q s))
|_,_=>false end.
Lemma esame_eq:forall a b,esame a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;destruct b;cbn[esame]in H;try discriminate H;
try(match goal with k:varkind |- _=>destruct k end;try discriminate H);try(match goal with k:varkind |- _=>destruct k end;try discriminate H);
try solve[repeat match goal with k:panLang.shape |- _=>destruct k end;discriminate H].
- apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- match type of H with name_eqb ?x ?y=true=>destruct(name_eqb_spec x y);[congruence|discriminate H] end.
- repeat match goal with k:panLang.shape |- _=>destruct k;try discriminate H end;f_equal;exact(IH _ _ H).
- f_equal;exact(IH _ _ H).
- apply andb_true_iff in H as [A H];apply N.eqb_eq in A.
match goal with |- Op ?f ?l=Op ?g ?m=>assert(l=m);[|subst m;f_equal;destruct f,g;cbn in A;congruence];revert m H;clear A;induction l as [|hd1 tl1 It];intros m H;destruct m as [|hd2 tl2];try discriminate H;[reflexivity|] end.
apply andb_true_iff in H as [P H];f_equal;[exact(IH _ _ P)|exact(It _ H)].
- match goal with |- Panop ?f ?l=Panop ?g ?m=>assert(l=m);[|subst m;f_equal;destruct f,g;reflexivity];revert m H;induction l as [|hd1 tl1 It];intros m H;destruct m as [|hd2 tl2];try discriminate H;[reflexivity|] end.
apply andb_true_iff in H as [P H];f_equal;[exact(IH _ _ P)|exact(It _ H)].
- apply andb_true_iff in H as [A H];apply N.eqb_eq in A;apply andb_true_iff in H as [P Q];apply IH in P;apply IH in Q;subst;f_equal;
match type of A with cmp_at ?f=cmp_at ?g=>destruct f,g;cbn in A;congruence end.
- apply andb_true_iff in H as [A H];apply N.eqb_eq in A;apply andb_true_iff in H as [P Q];apply IH in P;apply IH in Q;subst;f_equal;
match type of A with shift_at ?f=shift_at ?g=>destruct f,g;cbn in A;congruence end.
Qed.
Lemma psame_eq:forall a b,psame a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;destruct b;cbn[psame]in H;try discriminate H;try reflexivity;
repeat(match goal with k:varkind |- _=>destruct k end;try discriminate H);repeat(match goal with k:panLang.shape |- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true |- _=>apply andb_true_iff in H as [? ?] end;
repeat match goal with H:esame _ _=true |- _=>apply esame_eq in H;subst|H:psame _ _=true |- _=>apply IH in H;subst|H:name_eqb ?x ?y=true |- _=>destruct(name_eqb_spec x y);[subst|discriminate H] end;reflexivity.
Qed.
Definition with_insert (X:renv ->exp 64 ->prog 64 ->option N) l e q:option N:=match insert_loop with While f r=>if andb(esame e f)(psame q r)then Some insert_walk_price else X l e q|_=>X l e q end.
Lemma with_insert_ok F X:cost_loops X F ->cost_loops(with_insert X)F.
Proof.
intros H l e q n Q;unfold with_insert in Q.
pose proof(@insert_walk_work F) as W;destruct insert_loop as [| | | | | | | | |f r| | | | | | | | | | |];try exact(H l e q n Q).
destruct(andb _ _) eqn:A;[|exact(H l e q n Q)];apply andb_true_iff in A as [A B];apply esame_eq in A;apply psame_eq in B;subst f r;injection Q as <-.
intros s r t k _ M E Nt K;exact(W s r t k M E Nt K).
Qed.
End Qa2B.

Module QaXq.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Open Scope N_scope.

 

Import QaMj QFB Q8a QacH QatZ.
Import Lia List.
Import ListNotations.
Lemma fixed_row F f args n P k:@spec_ok F f(priced n P) ->
(forall vs,List.Forall2 ranged args vs ->n vs<=k) ->@row_fine F(f,(args,(k,top))).
Proof.
intros S A ps p sh Decl s vs M Loc Sh R r t j Run Nt W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(Wld:world_is s w)by(split;[reflexivity|intros;reflexivity]).
pose proof(S ps p sh Decl s w vs (fun i=>i<=k)(fun _ _ i=>i<=k) M Wld Loc Sh
(conj(fun i B=>N.le_trans _ _ _ B(A vs R))(fun _ _ i B _=>N.le_trans _ _ _ B(A vs R))) r t j Run Nt W)as X.
split;[|intros;apply top_all].
change(j<=k);destruct r as[[| | | |v| |]|];try exact X;destruct X as(? & _ & X);exact X.
Qed.
Definition bytes20:=[top;top;(20,20)].
Definition grant_rows:list row:=[
(strlit "rlp_put_u256",([top;top],(put_steps,top)));
(strlit "memcpy",(bytes20,(copy_steps 20,top)));
(strlit "rlp_encode_bytes",(bytes20,(string_steps 20,top)));
(strlit "keccak256",([top;(64,64);top],(sharp_steps 64,top)))].
Lemma grant_rows_ok F:List.Forall(@row_fine F)grant_rows.
Proof.
constructor;[refine(fixed_row F _ _ _ _ _ (put_u256_spec F) _);intros;apply N.le_refl|].
constructor;[refine(fixed_row F _ _ _ _ _ (memcpy_spec F) _)|].
- intros vs R;inversion R as[|? a ? va _ R1];subst;inversion R1 as[|? b ? vb _ R2];subst;inversion R2 as[|? c ? vc C R3];subst;inversion R3;subst.
destruct c as[[x]| |];try apply N.le_0_l;change(QM4.inside (20,20)(w2n x))in C;unfold QM4.inside in C;cbn in C;assert(X:w2n x=20)by lia;rewrite X;apply N.le_refl.
- constructor;[refine(fixed_row F _ _ _ _ _ (encode_bytes_spec F) _)|].
+ intros vs R;inversion R as[|? a ? va _ R1];subst;inversion R1 as[|? b ? vb _ R2];subst;inversion R2 as[|? c ? vc C R3];subst;inversion R3;subst.
destruct c as[[x]| |];try apply N.le_0_l;change(QM4.inside (20,20)(w2n x))in C;unfold QM4.inside in C;cbn in C;assert(X:w2n x=20)by lia;rewrite X;apply N.le_refl.
+ constructor;[refine(fixed_row F _ _ _ _ _ (keccak_spec F) _)|constructor].
intros vs R;inversion R as[|? a ? va _ R1];subst;inversion R1 as[|? b ? vb B R2];subst;inversion R2 as[|? c ? vc _ R3];subst;inversion R3;subst.
destruct b as[[x]| |];try apply N.le_refl;change(QM4.inside (64,64)(w2n x))in B;unfold QM4.inside in B;cbn in B;unfold sharp_price;assert(X:w2n x=64)by lia;rewrite X;apply N.le_refl.
Qed.
Definition grant_low:=sink (List.app grant_rows sharp_rows) 300 sign_low (strlit "recover_authority").
Eval vm_compute in normal_lookup grant_low(strlit "recover_authority").
End QaXq.

Module QaVe.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Definition alloc_row:rate_row:=(alloc_name,([],0)).
Definition lethal (p:prog 64):bool:=match p with panLang.Raise tag _=>negb(name_eqb tag evm_tag)|_=>false end.
Definition evm_handler (k:option(option(varkind*mlstring)*option(mlstring*(mlstring*prog 64)))):bool:=match k with Some(_,Some(tag,_))=>name_eqb tag evm_tag|_=>true end.
Definition gap_of f (l:renv) (args:list(exp 64)):N:=if name_eqb f alloc_name then match args with [e]=>fst(flat(range l e))|_=>0 end else 0.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option (N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list rate_row.
Variable R:list rate_row.
Fixpoint awalk fuel (l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>if lethal p then Some 0 else if special (alloc_row::R) p then match p with
| Seq a b=>if is_copy a then plus (Some 1) (plus (flat_part T X l a) (option_map (fun n=>n-C) (awalk fuel (stay a l) b))) else plus (Some 1) (plus (awalk fuel l a) (if gone l a then Some 0 else awalk fuel (behind a l) b))
| If e a b=>let g:=flat (range l e) in plus (Some (statement_steps p)) (if snd g=?0 then awalk fuel (refine e false l) b else if 1<=?fst g then awalk fuel (refine e true l) a else
match awalk fuel (refine e true l) a,awalk fuel (refine e false l) b with Some x,Some y=>Some (N.max x y)|_,_=>None end)
| Dec x _ e q=>plus (Some (statement_steps p)) (awalk fuel (setr x (range l e) l) q)
| DecCall x sh f args q=>plus (Some (statement_steps p)) (match rate_of R f (List.map (range l) args) with Some n=>plus (Some n) (awalk fuel (rdrop x l) q)|None=>
if floor_ok (DecCall x sh f args panLang.Skip) then plus (option_map fst (T f (List.map (range l) args))) (option_map (fun n=>n-C*gap_of f l args) (awalk fuel (rdrop x l) q)) else None end)
| panLang.Call kind f args=>if negb (evm_handler kind) then walk C T X P fuel l p else if writes_other_heap p then plus (Some (statement_steps p)) (plus (rate_of R f (List.map (range l) args)) (match kind with Some(_,Some(_,(_,h)))=>awalk fuel [] h|_=>Some 0 end)) else None
| _=>flat_part T X l p end else flat_part T X l p end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->reached_row root start f args out.
Hypothesis Xs:loops_reached root start X.
Definition alive_row (a:rate_row):Prop:=forall ps body sh,FLOOKUP guest_table (fst a)=Some (ps,(body,sh)) ->
forall (s:state 64 F) vs,reached root start body s ->mapped s ->has_heap s ->locals s=FEMPTY |++ ZIP (map fst ps,vs) ->List.map snd ps=List.map (shape_of (a:=64)) vs ->
List.Forall2 ranged (fst (snd a)) vs ->alive_at C s body (snd (snd a)).
Lemma rate_alive a:rate_holds C root start a ->alive_row a.
Proof. intros H ps body sh D s vs Re M Hp Lo Sh V;exact(alive_paid C s body _(H ps body sh D s vs Re M Hp Lo Sh V)). Qed.
Hypothesis Ps:List.Forall (rate_holds C root start) P.
Hypothesis Rs:List.Forall alive_row R.
Lemma row_alive f es n vs body ls sh (s:state 64 F) l:rate_of R f (List.map (range l) es)=Some n ->reached root start body (set_locals ls (dec_clock s)) ->mapped s ->has_heap s ->knows s l ->
extra.OPT_MMAP (eval s) es=Some vs ->lookup_code guest_table f vs=Some (body,(ls,sh)) ->alive_at C (set_locals ls (dec_clock s)) body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V) as A.
unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b sh']]|] eqn:D;[|discriminate L].
destruct(andb _ _) eqn:Cc;[|discriminate L];injection L as <- <- <-;apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map (shape_of (a:=64)) vs).
{ clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as [|[g [pats k]] r Hd Hr IH];cbn [rate_of] in Q;[discriminate Q|].
destruct(name_eqb_spec f g) as [->|Df];cbn [andb] in Q;[|exact(IH Hr Q)].
destruct(QM4.fits _ pats) eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D (set_locals _ (dec_clock s)) vs Rb M H eq_refl Shp (fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_alive l p n (s:state 64 F):flat_part T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->alive_at C s p n.
Proof. intros Q Re M H K;destruct(flat_paid T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(alive_flat C s p n Fl M H B). Qed.
Theorem awalk_ok fuel:forall p l n (s:state 64 F),awalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->alive_at C s p n.
Proof.
induction fuel as [|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn [awalk] in Q].
destruct(lethal p) eqn:Le.
{ injection Q as <-;destruct p;try discriminate Le;apply alive_raise;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special (alloc_row::R) p) eqn:Sp;[|exact(leaf_alive l p n s Q Re M H K)].
clear Sp;destruct p as [|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_alive l _ n s Q Re M H K).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply alive_dec;intros v V Shp.
refine(IH _ _ _ _ Q (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H _);exact(knows_set s l _ _ v K (range_sound s l K _ v V)).
- destruct(is_copy p1) eqn:Cp;apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
+ destruct(awalk fuel _ p2) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
destruct(flat_paid T X root start Ts Xs l p1 a s Qa (reached_child _ _ _ _ _ _ Re (seq_left_run p1 p2 s)) M K) as [B Fl].
apply alive_copy;[exact M|exact H|exact Fl|exact B|intros u E;exact(copy_grows s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_stay p1 l s u K E)).
+ apply alive_seq;[exact(IH _ _ _ _ Qa (reached_child _ _ _ _ _ _ Re (seq_left_run p1 p2 s)) M H K)|intros u E Hu].
destruct(gone l p1) eqn:Gn;[destruct(gone_leaves p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_behind p1 l s u K E)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply alive_if;intros w V.
pose proof(range_sound s l K _ _ V) as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V) as Kr;pose proof(reached_child _ _ _ _ _ _ Re (branch_run _ _ _ s w V)) as Edge.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in *.
+ apply bool_decide_spec in Z;subst w;change(w2n (n2w 0:word 64)) with 0 in Rg.
destruct(N.eqb_spec (snd (flat (range l e))) 0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1 (fst (flat (range l e))));[lia|].
destruct(awalk fuel _ p1) as [a|];[|discriminate Q];destruct(awalk fuel _ p2) as [b|] eqn:Qb;[|discriminate Q];injection Q as <-.
exact(alive_more C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+ assert(W1:1<=w2n w) by (destruct(N.eq_dec (w2n w) 0) as [Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2 (bool_decide_spec _) eq_refl) in Z;discriminate Z|lia]).
destruct(N.eqb_spec (snd (flat (range l e))) 0);[lia|].
destruct(N.leb_spec 1 (fst (flat (range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(awalk fuel _ p1) as [a|] eqn:Qa;[|discriminate Q];destruct(awalk fuel _ p2) as [b|];[|discriminate Q];injection Q as <-.
exact(alive_more C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(evm_handler kind) eqn:Hk;cbn [negb] in Q;[|exact(alive_paid C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with (if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q] end.
apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
apply alive_call;[exact M| |exact Pure| |].
+ intros body ls rt En;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(row_alive _ _ a vs body ls rt s l Qa (reached_child _ _ _ _ _ _ Re (called_run _ _ _ s body ls rt En)) M H K V L).
+ intros dst tag key hd ->;cbn [evm_handler] in Hk;destruct(name_eqb_spec tag evm_tag);[assumption|discriminate Hk].
+ intros dst tag key hd en -> Step Me He;exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re Step) Me He (knows_none _ en)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->).
assert(Cont:forall b,awalk fuel (rdrop y l) p=Some b ->forall en,child_run (DecCall y sh f args p) s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->alive_at C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re Step) Me He (other_locals l y s en K Oth)). }
destruct(rate_of R _ _) as [a0|] eqn:Rt.
+ apply plus_some in Q as (a & b & [= <-] & Qb & ->);apply alive_bind;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(row_alive _ _ a0 vs body ls rt s l Rt (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M H K V L).
+ destruct(floor_ok _) eqn:Fl;[|discriminate Q];apply plus_some in Q as (a & b & Qa & Qb & ->).
destruct(T _ _) as [[a1 ret]|] eqn:Tq;[|discriminate Qa];cbn [option_map fst] in Qa;injection Qa as <-.
destruct(awalk fuel _ p) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
apply alive_bind_flat;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
* intros body ls rt En r t k E Nt W;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(proj1 (reached_paid root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M K eq_refl V L E Nt W)).
* intros body ls rt v z En E Fr;unfold gap_of.
destruct(name_eqb_spec f alloc_name) as [->|_];[|lia].
destruct args as [|e0 [|? ?]];try lia.
destruct(eval s e0) as [[[w]| |]|] eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev) as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev (proj1 Rg) En E). }
all:exfalso;clear -En Ev M;destruct En as (vs & V & L & _);cbn [extra.OPT_MMAP] in V;rewrite Ev in V;first[discriminate V|injection V as <-;
rewrite (proj1 M) in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _) eqn:Cc in L;[apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
 
Definition next_alive fuel (a:mlstring*list rng):list rate_row:=match FLOOKUP guest_table (fst a) with None=>R|Some (ps,(p,_))=>match awalk fuel (List.combine (List.map fst ps) (snd a)) p with None=>R
| Some n=>if andb (distinct (List.map fst ps)) (Nat.eqb (List.length ps) (List.length (snd a))) then (fst a,(snd a,n))::R else R end end.
Lemma next_alive_ok fuel a:List.Forall alive_row (next_alive fuel a).
Proof.
unfold next_alive;destruct(FLOOKUP guest_table (fst a)) as [[ps [p sh]]|] eqn:D;[|exact Rs].
destruct(awalk fuel _ p) as [n|] eqn:Q;[|exact Rs];destruct(andb _ _) eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as [Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn [fst snd] in *;rewrite D in D';injection D' as <- <- <-.
refine(awalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_alive C T X P fuel l R:list rate_row:=List.fold_left (fun R a=>next_alive C T X P R fuel a) l R.
Lemma fold_alive_ok {F:Type} root (start:state 64 F) C T X P fuel l:(forall f args out,T f args=Some out ->reached_row root start f args out) ->loops_reached root start X ->List.Forall (rate_holds C root start) P ->
forall R,List.Forall (alive_row C root start) R ->List.Forall (alive_row C root start) (fold_alive C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as [|a l IH];intros R E;[exact E|unfold fold_alive in *;cbn [List.fold_left];apply IH;exact(next_alive_ok C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End QaVe.

Module Qa5i.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGE QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.



Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import list.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.
Import words alignment.

Import SourceSemantics.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst source_work.
 
Definition quick_low:summary_map:=sharp_low|+(strlit"u256_divmod",quick_word)|+(strlit"u256_div",quick_quotient)|+(strlit"u256_mod",quick_mod)|+(strlit"u256_mulmod",quick_remainder)|+(strlit"u256_addmod",quick_remainder)|+(strlit"fn_mul",quick_field)|+(strlit"trie_lookup",QaZ8.trie_lookup_price).
Lemma quick_low_env F:@normal_env F (normal_lookup quick_low).
Proof.
unfold quick_low.
refine(put_name _ _ _ _ _);[|refine(named "trie_lookup" (function_body guestFn_trie_lookup) _ _ _);[vm_compute;reflexivity|exact(QaZ8.trie_lookup_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "fn_mul" (function_body guestFn_fn_mul) _ _ _);[vm_compute;reflexivity|exact(quick_field_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_addmod" (function_body guestFn_u256_addmod) _ _ _);[vm_compute;reflexivity|exact(quick_addmod_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_mulmod" (function_body guestFn_u256_mulmod) _ _ _);[vm_compute;reflexivity|exact(quick_mulmod_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_mod" (function_body guestFn_u256_mod) _ _ _);[vm_compute;reflexivity|exact(quick_mod_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_div" (function_body guestFn_u256_div) _ _ _);[vm_compute;reflexivity|exact(quick_quotient_work F)]].
refine(put_name _ _ _ _ _);[|refine(named "u256_divmod" (function_body guestFn_u256_divmod) _ _ _);[vm_compute;reflexivity|exact(quick_word_work F)]].
exact(@low_env F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");
Do(Row 400 "memeq" [top;top;(0,0)]);
Do(Row 400 "memeq" [top;top;(8,8)]);
Do(Row 400 "memeq" [top;top;(16,16)]);
Do(Row 400 "memeq" [top;top;(20,20)]);
Do(Row 400 "memeq" [top;top;(32,32)]);
Do(Row 400 "memeq" [top;top;(40,40)]);
Do(Row 400 "memeq" [top;top;(48,48)]);
Do(Row 400 "memeq" [top;top;(52,52)]);
Do(Row 400 "memeq" [top;top;(56,56)]);
Do(Sink 300 "memeq");
Do(Sink 300 "htab_has");
Do(Sink 300 "is_warm_address");
Do(Sink 300 "access_gas_cost");
Do(Sink 300 "trap_with");
Do(Sink 300 "alloc");
Do(Row 400 "memcpy" [top;top;(0,0)]);
Do(Row 400 "memcpy" [top;top;(1,1)]);
Do(Row 400 "memcpy" [top;top;(3,3)]);
Do(Row 400 "memcpy" [top;top;(8,8)]);
Do(Row 400 "memcpy" [top;top;(12,12)]);
Do(Row 400 "memcpy" [top;top;(20,20)]);
Do(Row 400 "memcpy" [top;top;(21,21)]);
Do(Row 400 "memcpy" [top;top;(24,24)]);
Do(Row 400 "memcpy" [top;top;(28,28)]);
Do(Row 400 "memcpy" [top;top;(32,32)]);
Do(Row 400 "memcpy" [top;top;(40,40)]);
Do(Row 400 "memcpy" [top;top;(44,44)]);
Do(Row 400 "memcpy" [top;top;(48,48)]);
Do(Row 400 "memcpy" [top;top;(52,52)]);
Do(Row 400 "memcpy" [top;top;(56,56)]);
Do(Row 400 "memcpy" [top;top;(64,64)]);
Do(Row 400 "memcpy" [top;top;(76,76)]);
Do(Row 400 "memcpy" [top;top;(80,80)]);
Do(Row 400 "memcpy" [top;top;(88,88)]);
Do(Row 400 "memcpy" [top;top;(96,96)]);
Do(Row 400 "memcpy" [top;top;(112,112)]);
Do(Row 400 "memcpy" [top;top;(144,144)]);
Do(Row 400 "memcpy" [top;top;(160,160)]);
Do(Row 400 "memcpy" [top;top;(184,184)]);
Do(Row 400 "memcpy" [top;top;(192,192)]);
Do(Sink 300 "memcpy");
Do(Sink 300 "htab_grow");
Do(Sink 300 "htab_new_node");
Do(Sink 300 "htab_new_leaf");
Do(Sink 300 "htab_first_diff");
Do(Sink 300 "htab_new_internal");
Do(Sink 300 "htab_set");
Do(Sink 300 "htab_get");
Do(Sink 300 "record_pre_state_read");
Do(Sink 300 "heap_mark");
Do(Row 400 "memzero" [top;(8,8)]);
Do(Row 400 "memzero" [top;(12,12)]);
Do(Row 400 "memzero" [top;(16,16)]);
Do(Row 400 "memzero" [top;(20,20)]);
Do(Row 400 "memzero" [top;(24,24)]);
Do(Row 400 "memzero" [top;(32,32)]);
Do(Row 400 "memzero" [top;(63,63)]);
Do(Row 400 "memzero" [top;(64,64)]);
Do(Row 400 "memzero" [top;(80,80)]);
Do(Row 400 "memzero" [top;(88,88)]);
Do(Row 400 "memzero" [top;(96,96)]);
Do(Row 400 "memzero" [top;(104,104)]);
Do(Row 400 "memzero" [top;(120,120)]);
Do(Row 400 "memzero" [top;(128,128)]);
Do(Row 400 "memzero" [top;(136,136)]);
Do(Row 400 "memzero" [top;(176,176)]);
Do(Row 400 "memzero" [top;(192,192)]);
Do(Row 400 "memzero" [top;(200,200)]);
Do(Row 400 "memzero" [top;(248,248)]);
Do(Row 400 "memzero" [top;(256,256)]);
Do(Row 400 "memzero" [top;(280,280)]);
Do(Sink 300 "memzero");
Do(Sink 300 "keccak_f1600");
Do(Sink 300 "keccak_absorb_block");
Do(Row 400 "keccak256" [top;(20,20);top]);
Do(Row 400 "keccak256" [top;(24,24);top]);
Do(Row 400 "keccak256" [top;(32,32);top]);
Do(Row 400 "keccak256" [top;(64,64);top]);
Do(Sink 300 "keccak256");
Do(Row 400 "key_to_nibbles" [top;(20,20);top]);
Do(Row 400 "key_to_nibbles" [top;(32,32);top]);
Do(Sink 300 "key_to_nibbles");
Do(Sink 300 "mpt_fail");
Do(Sink 300 "trie_walk");
Do(Sink 300 "trie_lookup");
Do(Sink 300 "heap_release");
Do(Sink 300 "ws_account_leaf");
Do(Sink 300 "rlp_fail");
Do(Sink 300 "rlp_read_length");
Do(Sink 300 "rlp_item_header");
Do(Sink 300 "scratch_mark");
Do(Sink 300 "scratch_release");
Do(Sink 300 "rlp_validate_items");
Do(Sink 300 "rlp_item_total");
Do(Sink 300 "rlp_list_count");
Do(Sink 300 "rlp_item");
Do(Sink 300 "rlp_decode_fully");
Do(Sink 300 "rlp_item_total_unchecked");
Do(Sink 300 "rlp_list_to_slices");
Do(Sink 300 "decode_account_from_leaf");
Do(Sink 300 "ws_get_account_optional");
Do(Sink 300 "get_pre_state_account_optional");
Do(Sink 300 "get_account_optional");
Do(Sink 300 "acct_new");
Do(Sink 300 "acct_empty");
Do(Sink 300 "get_account");
Do(Sink 300 "ws_storage_root_of");
Do(Sink 300 "ws_account_has_storage");
Do(Sink 300 "account_has_storage");
Do(Sink 300 "account_deployable");
Do(Sink 300 "acct_copy");
Do(Sink 300 "u256_is_zero");
Do(Sink 300 "acct_is_empty");
Do(Sink 300 "add_sat");
Do(Sink 300 "bswap64");
Do(Sink 300 "address_to_u256");
Do(Sink 300 "bit_length64");
Do(Sink 300 "be_top_bit");
Do(Sink 300 "block_env");
Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);
Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);
Do(Sink 300 "buffer_read");
Do(Sink 300 "calculate_blob_gas_price");
Do(Sink 300 "sk_make");
Do(Sink 300 "nodedb_lookup");
Do(Sink 300 "ws_get_code");
Do(Sink 300 "get_code");
Do(Sink 300 "ext_code_of");
Do(Sink 300 "is_valid_delegation");
Do(Sink 300 "calculate_delegation_cost");
Do(Sink 300 "calculate_message_call_gas");
Do(Sink 300 "ceil32");
Do(Sink 300 "charge_gas");
Do(Sink 300 "charge_state_gas");
Do(Sink 300 "sat_word");
Do(Sink 300 "words_of");
Do(Sink 300 "mul64x64");
Do(Sink 300 "memory_gas_cost");
Do(Sink 300 "extend_memory_cost1");
Do(Sink 300 "frame_mem_alloc");
Do(Sink 300 "extend_memory");
Do(Sink 300 "charge_with_memory");
Do(Sink 300 "check_gas");
Do(Sink 300 "scratch_alloc");
Do(Sink 300 "msg_new_scratch");
Do(Sink 300 "child_message");
Do(Sink 300 "code_imm");
Do(Sink 300 "compact_to_nibbles");
Do(Sink 300 "rlp_be_len");
Do(Sink 300 "rlp_put_be");
Do(Sink 300 "rlp_write_header");
Do(Sink 300 "rlp_encode_bytes");
Do(Sink 300 "rlp_encode_word");
Do(Sink 300 "rlp_header_len");
Do(Sink 300 "rlp_list_header_len");
Do(Sink 300 "rlp_encode_list_header");
Do(Sink 300 "compute_contract_address");
Do(Sink 300 "compute_create2_contract_address");
Do(Sink 300 "compute_jumpdests");
Do(Sink 300 "stack_pop");
Do(Sink 300 "pc_add");
Do(Sink 300 "copy_from_buffer");
Do(Sink 300 "jset");
Do(Sink 300 "set_account");
Do(Sink 300 "htab_item");
Do(Sink 300 "htab_del");
Do(Sink 300 "jdel");
Do(Sink 300 "destroy_storage");
Do(Sink 300 "destroy_account");
Do(Sink 300 "modify_state_commit");
Do(Sink 300 "set_code");
Do(Sink 300 "create_finish");
Do(Sink 300 "min");
Do(Sink 300 "credit_state_gas_refund");
Do(Sink 300 "decode_single");
Do(Sink 300 "decode_witness_to_mpt");
Do(Sink 300 "u256_to_digits");
Do(Sink 300 "digits_len");
Do(Sink 300 "digits_to_u256");
Do(Sink 300 "div64by32");
Do(Sink 300 "nlz32");
Do(Sink 300 "divmnu");
Do(Sink 300 "digits_divmod");
Do(Sink 300 "st_be32");
Do(Sink 300 "st_be64");
Do(Sink 300 "u256_to_be32");
Do(Sink 300 "lst_push");
Do(Sink 300 "log_append");
Do(Sink 300 "emit_transfer_log");
Do(Sink 300 "extend_memory_cost2");
Do(Sink 300 "state_restore");
Do(Sink 300 "refill_frame_state_gas");
Do(Sink 300 "frame_halt");
Do(Sink 300 "htab_truncate");
Do(Sink 300 "rollback_child_access");
Do(Sink 300 "incorporate_child_on_error");
Do(Sink 300 "set_retdata");
Do(Sink 300 "stack_push");
Do(Sink 300 "htab_union_into");
Do(Sink 300 "incorporate_child_on_success");
Do(Sink 300 "frame_mem_release");
Do(Sink 300 "frame_exception");
Do(Sink 300 "frame_mem_mark");
Do(Sink 300 "lst_new_scratch");
Do(Sink 300 "htab_new_scratch");
Do(Sink 300 "htab_count");
Do(Sink 300 "frame_new");
Do(Sink 300 "frame_open");
Do(Sink 300 "u256_lt");
Do(Sink 300 "u256_sub");
Do(Sink 300 "u256_add");
Do(Sink 300 "move_ether");
Do(Sink 300 "is_zero_bytes");
Do(Sink 300 "precompile_index");
Do(Sink 300 "state_snapshot");
Do(Sink 300 "mark_account_created");
Do(Sink 300 "increment_nonce");
Do(Sink 300 "warm_address");
Do(Sink 300 "is_account_alive");
Do(Sink 300 "stor_lookup");
Do(Sink 300 "ws_storage_trie");
Do(Sink 300 "ws_get_storage");
Do(Sink 300 "get_storage");
Do(Sink 300 "get_storage_original");
Do(Sink 300 "get_transient_storage");
Do(Sink 300 "htab_new");
Do(Sink 300 "is_valid_jumpdest");
Do(Sink 300 "is_warm_storage_key");
Do(Sink 300 "iso_horner_fp");
Do(Sink 300 "iso_horner_fp2");
Do(Sink 300 "iso_map_g1");
Do(Sink 300 "iso_map_g2");
Do(Sink 300 "swu_sqrt_division_fp2");
Do(Sink 300 "swu_g2");
Do(Sink 300 "map_fp2_to_g2");
Do(Sink 300 "swu_sqrt_division_fp");
Do(Sink 300 "swu_g1");
Do(Sink 300 "map_fp_to_g1");
Do(Sink 300 "max");
Do(Sink 300 "node_new_branch");
Do(Sink 300 "node_new_ext");
Do(Sink 300 "node_new_hashed");
Do(Sink 300 "node_new_leaf");
Do(Sink 300 "op_add");
Do(Sink 300 "u256_add_carry");
Do(Sink 300 "udivmod");
Do(Sink 300 "u256_divmod");
Do(Sink 300 "u256_mod");
Do(Sink 300 "u256_addmod");
Do(Sink 300 "op_addmod");
Do(Sink 300 "op_address");
Do(Sink 300 "op_and");
Do(Sink 300 "to_address_masked");
Do(Sink 300 "warm_after_charge");
Do(Sink 300 "op_balance");
Do(Sink 300 "op_basefee");
Do(Sink 300 "op_blobbasefee");
Do(Sink 300 "op_blobhash");
Do(Sink 300 "track_ancestor_access");
Do(Sink 300 "op_blockhash");
Do(Sink 300 "u256_limb");
Do(Sink 300 "u256_byte");
Do(Sink 300 "stack_push_word");
Do(Sink 300 "op_byte");
Do(Sink 300 "op_calldatacopy");
Do(Sink 300 "op_calldataload");
Do(Sink 300 "op_calldatasize");
Do(Sink 300 "op_caller");
Do(Sink 300 "op_callvalue");
Do(Sink 300 "op_chainid");
Do(Sink 300 "u256_bit_length");
Do(Sink 300 "op_clz");
Do(Sink 300 "op_codecopy");
Do(Sink 300 "op_codesize");
Do(Sink 300 "op_coinbase");
Do(Sink 300 "require_not_static");
Do(Sink 300 "op_stop");
Do(Sink 300 "u256_mul");
Do(Sink 300 "op_mul");
Do(Sink 300 "op_sub");
Do(Sink 300 "u256_div");
Do(Sink 300 "op_div");
Do(Sink 300 "u256_neg");
Do(Sink 300 "u256_abs");
Do(Sink 300 "u256_sdiv");
Do(Sink 300 "op_sdiv");
Do(Sink 300 "op_mod");
Do(Sink 300 "u256_smod");
Do(Sink 300 "op_smod");
Do(Sink 300 "u256_mul_full");
Do(Sink 300 "u256_mulmod");
Do(Sink 300 "op_mulmod");
Do(Sink 300 "u256_byte_length");
Do(Sink 300 "u256_bit");
Do(Sink 300 "u256_exp");
Do(Sink 300 "op_exp");
Do(Sink 300 "u256_shl");
Do(Sink 300 "u256_or");
Do(Sink 300 "u256_not");
Do(Sink 300 "u256_and");
Do(Sink 300 "u256_signextend");
Do(Sink 300 "op_signextend");
Do(Sink 300 "stack_push_bool");
Do(Sink 300 "op_lt");
Do(Sink 300 "u256_gt");
Do(Sink 300 "op_gt");
Do(Sink 300 "u256_slt");
Do(Sink 300 "op_slt");
Do(Sink 300 "u256_sgt");
Do(Sink 300 "op_sgt");
Do(Sink 300 "u256_eq");
Do(Sink 300 "op_eq");
Do(Sink 300 "op_iszero");
Do(Sink 300 "op_or");
Do(Sink 300 "op_xor");
Do(Sink 300 "op_not");
Do(Sink 300 "op_shl");
Do(Sink 300 "u256_shr");
Do(Sink 300 "op_shr");
Do(Sink 300 "u256_sar");
Do(Sink 300 "op_sar");
Do(Sink 300 "op_keccak");
Do(Sink 300 "op_origin");
Do(Sink 300 "op_gasprice");
Do(Sink 300 "op_extcodesize");
Do(Sink 300 "op_extcodecopy");
Do(Sink 300 "op_returndatasize");
Do(Sink 300 "op_returndatacopy");
Do(Sink 300 "op_extcodehash");
Do(Sink 300 "op_timestamp");
Do(Sink 300 "op_number");
Do(Sink 300 "op_prevrandao");
Do(Sink 300 "op_gaslimit");
Do(Sink 300 "op_selfbalance");
Do(Sink 300 "op_slotnum");
Do(Sink 300 "op_pop");
Do(Sink 300 "op_mload");
Do(Sink 300 "op_mstore");
Do(Sink 300 "op_mstore8");
Do(Sink 300 "warm_storage_key");
Do(Sink 300 "op_sload");
Do(Sink 300 "set_storage");
Do(Sink 300 "op_sstore");
Do(Sink 300 "op_jump");
Do(Sink 300 "op_jumpi");
Do(Sink 300 "op_pc");
Do(Sink 300 "op_msize");
Do(Sink 300 "op_gas");
Do(Sink 300 "op_jumpdest");
Do(Sink 300 "op_tload");
Do(Sink 300 "set_transient_storage");
Do(Sink 300 "op_tstore");
Do(Sink 300 "op_mcopy");
Do(Sink 300 "op_push");
Do(Sink 300 "op_dup");
Do(Sink 300 "stack_swap_positions");
Do(Sink 300 "op_swap");
Do(Sink 300 "op_log");
Do(Sink 300 "op_dupn");
Do(Sink 300 "op_swapn");
Do(Sink 300 "op_exchange");
Do(Sink 300 "op_return");
Do(Sink 300 "op_revert");
Do(Sink 300 "op_selfdestruct");
Do(Sink 300 "rmd_f");
Do(Sink 300 "rmd_k");
Do(Sink 300 "rmd_kp");
Do(Sink 300 "st_le32");
Do(Sink 300 "st_le64");
Do(Sink 300 "u256_fits_word");
Do(Sink 300 "u256_from_word")].

Definition fixed:state2:=List.fold_left(take_order trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply orders_good;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(sharp_rows_ok F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known upper_map all_loops with_insert.
Lemma fixed_rows_ok F:List.Forall (row_fine F) fixed_rows.
Proof. rewrite <-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows (P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(upper_map P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in with_insert(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall (given_on root start) P ->holds root start (op_rows P).
Proof.
intro G;exact(least_holds root start _ _ (rows_hold root start P G) (fine_rows root start _ (known_ok F _ _ (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:loops_reached root start op_loops.
Proof.
exact(fine_loops root start _ (with_insert_ok F _ (all_loops_ok F trial_text 40 _ _ (trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End Qa5i.

Module QbiM.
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
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import words alignment.
Import panSem panProps.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.

Import Qa8 QGE QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.



Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe Qa5i.

Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table source_work.
 
Section Tags.
Definition no_calls (f:funname):bool:=false.
Definition trap_calls (f:funname):bool:=name_eqb f (strlit "trap_with").
Definition grow_calls (f:funname):bool:=name_eqb f (strlit "alloc")||name_eqb f (strlit "memcpy").
Lemma body_at f (vs:list(panSem.v 64)) b ls sh p:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table f)=Some p ->lookup_code guest_table f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP guest_table f)as[[ps[q rt]]|];[|discriminate D];injection D as <-;destruct(andb _ _)in L;[injection L as <- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "trap_with"))=Some(function_body guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "alloc"))=Some(function_body guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "memcpy"))=Some(function_body guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaKq.excludes_tag evm_tag F (function_body guestFn_trap_with).
Proof. refine(@QaKq.avoids_exception_sound evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f (vs:list(panSem.v 64)) b ls rt,trap_calls f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@QaKq.excludes_tag evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(name_eqb_spec f (strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f (vs:list(panSem.v 64)) b ls rt,grow_calls f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->@QaKq.excludes_tag evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as [A|A].
- destruct(name_eqb_spec f (strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaKq.avoids_exception_sound evm_tag trap_calls (@trap_calls_free) F _ _);vm_compute;reflexivity.
- destruct(name_eqb_spec f (strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaKq.avoids_exception_sound evm_tag trap_calls (@trap_calls_free) F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaKq.excludes_tag evm_tag F (function_body guestFn_htab_grow).
Proof. refine(@QaKq.avoids_exception_sound evm_tag grow_calls (@grow_calls_free) F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes (c:word 64):32<=w2n(word_mul (word_add (word_mul c (n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2) mod 18446744073709551616=2*q /\r=q) by
(exists(((a*2) mod 18446744073709551616)/2),(((a*2) mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q & _ & -> & _);lia.
Qed.
Lemma alloc_entry:FLOOKUP guest_table (strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP (locals s) (strlit "ncap")=Some(ValWord(word_mul c (n2w 2))).
Definition eats (I:state 64 F ->Prop) p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s /\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I (Dec key sh e q) d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as <- <-;discriminate S].
destruct(bool_decide _);[|injection E as <- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as <- <-;exact(Q (set_var key v s) z o (K s v Is Ev) M H B S).
Qed.
Definition still (p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as <-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as <-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->QvP.floor_ok p=true ->eats even q b ->eats even (Seq p q) b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|] u]eqn:L.
- injection E as <- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);
pose proof(straight_none p s u _ St L S)as X;discriminate X.
- destruct(floor_room p s u None Fl M H L eq_refl)as(X & Y).
assert(Iu:even u)by(destruct Is as(c & C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(mapped_preserved _ _ _ _ L M)Y E S)as(X2 & Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->
eats even q b ->eats even (DecCall key sh (strlit "alloc") [e] q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body [ls rt]]|]eqn:L;[|injection E as <- <-;discriminate S].
cbn [extra.OPT_MMAP] in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as <-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh as [|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as <- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as <- <-;discriminate S).
destruct(andb _ _);[|injection E as <- <-;discriminate S].
rewrite <-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(alloc_drop en z w _ (M:mapped en) H ltac:(unfold has_word;cbn;reflexivity) B)as(X & Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as <- <-;
assert(Ie:even en)by(destruct Is as(c & C);exists c;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);
destruct(Q en y o Ie(mapped_preserved _ _ _ _ B (M:mapped (set_locals _ (dec_clock s))))Y Qe S)as(X2 & Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with |-room ?w0+_<=_=>change(room w0)with(room y) end;lia|exact Y2].
Qed.
Lemma eats_floor I p:QvP.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(floor_room p s t r Ok M H E(settles_resumes r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats (fun _=>True) (function_body guestFn_htab_grow) 32.
Proof.
refine(eats_dec _ (fun _=>True) _ _ _ _ _ _ (fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP (locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as <-;exists c;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v (c & C) _;exists c;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w (c & C) Ev;cbn [eval] in Ev.
replace w with(word_mul (word_add (word_mul c (n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as <-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match normal_lookup sharp_low (strlit "htab_grow") with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@fine_budget F statement_steps (function_body guestFn_htab_grow) grow_flat.
Proof. refine(env_price sharp_low "htab_grow" _ _ low_env _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root (start:state 64 F):alive_row lean_rate root start (strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=function_body guestFn_htab_grow)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn [alive] in A;destruct(name_eqb_spec m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _ (proj1 M) E). }
destruct(grow_eats s t r I M H E S)as(X & Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn [fst snd];nia.
Qed.
End Even.
End QbiM.

Module QbeT.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGE QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import Qac QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.


Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.

Import QaZ8.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Import QaGE.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe Qa5i.

Import QbiM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].

Definition decode_fee_of:=match QKD.rate_of hot_layers (strlit "_decode_witness_node") with Some n=>n|None=>0 end.
Definition decode_fee:=Eval vm_compute in decode_fee_of.
Definition fast_fee_of:=match grow lean_rate (op_rows extras) op_loops 100%nat [] (function_body guestFn_ws_get_account_optional) with Some n=>n|None=>0 end.
Definition fast_fee:=Eval vm_compute in fast_fee_of.
Lemma fast_fee_ok:is_some (grow lean_rate (op_rows extras) op_loops 100%nat [] (function_body guestFn_ws_get_account_optional)) fast_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition ws_row:rate_row:=(strlit "ws_get_account_optional",([top],fast_fee)).
Definition decode_row:rate_row:=(strlit "_decode_witness_node",([top;top;top],decode_fee)).
Definition op_paid T X:=fold_rates lean_rate T X 200 late_names (ws_row::fold_rates lean_rate T X 200 tab_names [with_pre pre_new;decode_row]).
Definition op_base T X P:=fold_alive lean_rate T X P 200 late_names (ws_row::fold_alive lean_rate T X P 200 tab_names ((strlit "htab_grow",([top],0))::P)).
Definition op_mid T X P:=fold_alive lean_rate T X P 200 rate_plan (op_base T X P).
Definition op_high T X P:=fold_alive lean_rate T X P 200 create_plan (op_mid T X P).
Definition op_exit T X P:=fold_alive lean_rate T X P 200 exit_plan (op_base T X P).
Definition op_arm T X P R a:=awalk lean_rate T X P R 200 [(strlit "op",a)] dispatcher.
Definition mid_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of (op_arm T X P (op_mid T X P)) paid_ranges.
Definition mid_flat_of:=match mid_most with Some n=>n|None=>0 end.
Definition mid_flat:=Eval vm_compute in mid_flat_of.
Print mid_flat.
Lemma mid_checked:is_some mid_most mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition high_most:=let T:=op_rows extras in let X:=op_loops in let P:=op_paid T X in most_of (op_arm T X P (op_high T X P)) split_all.
Definition high_flat_of:=match high_most with Some n=>n|None=>0 end.
Definition high_flat:=Eval vm_compute in high_flat_of.
Print high_flat.


Definition op_select R:=awalk lean_rate (op_rows extras) op_loops [] R 200 [] frame_step_select.
Definition select_flat_of:=match op_select [(dispatch_name,([top],high_flat))] with Some n=>n|None=>0 end.
Definition select_flat:=Eval vm_compute in select_flat_of.
Print select_flat.


Definition exit_given:=List.app extras [(strlit "incorporate_child_on_success",scratch_merge_flat);List.last restore_given (strlit "state_restore",0)].
Definition exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=op_paid (op_rows extras) X in awalk lean_rate T X P (op_exit T X P) 200 [] frame_finish_select.
Definition exit_flat_of:=match exit_quote with Some n=>n|None=>0 end.
Definition exit_flat:=Eval vm_compute in exit_flat_of.
Print exit_flat.



Local Opaque evaluate guest_table guestAst source_work fixed fixed_rows sharp_rows known upper_map walk awalk op_rows op_loops fold_rates fold_alive grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre pre_new).
Hypothesis Hot:paid_env witness_rate root start (QKD.rate_of hot_layers).
Lemma decode_holds:rate_holds lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change (FLOOKUP guest_table (strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QKD.rate_of hot_layers (strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QvP.floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(QawA.hot_rate_lift root start body _ B P s Site M H).
Qed.
Lemma ws_holds:rate_holds lean_rate root start ws_row.
Proof.
intros ps body sh D s vs R M H _ _ _.
assert(E:body=function_body guestFn_ws_get_account_optional) by exact(f_equal body_of (eq_trans (eq_sym D) ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start (op_rows_hold root start extras Given) (op_loops_hold root start) 100%nat _ [] _ s (is_some_eq _ _ fast_fee_ok) R M H (knows_none F s)).
Qed.
Lemma paid_hold:List.Forall (rate_holds lean_rate root start) (op_paid (op_rows extras) op_loops).
Proof.
unfold op_paid;apply fold_rates_ok;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact ws_holds|]].
apply fold_rates_ok;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|constructor;[exact Pre|constructor;[exact decode_holds|constructor]]].
Qed.
Lemma base_hold P:List.Forall (given_on root start) P ->List.Forall (alive_row lean_rate root start) (op_base (op_rows P) op_loops (op_paid (op_rows extras) op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof paid_hold as Q.
unfold op_base;apply fold_alive_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(rate_alive _ _ _ _ ws_holds)|]].
apply fold_alive_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _ (rate_alive _ _ _) Q).
Qed.
Lemma mid_hold:List.Forall (alive_row lean_rate root start) (op_mid (op_rows extras) op_loops (op_paid (op_rows extras) op_loops)).
Proof. unfold op_mid;apply fold_alive_ok;[exact(op_rows_hold root start extras Given)|apply op_loops_hold|exact paid_hold|exact(base_hold extras Given)]. Qed.








End Alive.
End QbeT.

Module QbJu.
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
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGE QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import Qac QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.


Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.

Import QaZ8.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Import QaGE.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe Qa5i.

Import QbiM.
Import QbeT.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaF QaO QN2 QgT QdG Qq1 QbO QE9 QmR QrG QhS QN QT QbB QfG Qt4.
Import QJ Q2d QIO QbV.
Import QuS QaqK Qaw0 Q5H Qamw Qal2 QanA QamJ Q37 Qanc QarA QT2.
Import Qhm Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import QLm QG1 QQ QQN QxF QvP Qat0 Qaa9 QXQ QM4.
Import QaU QHa Qbf Qfs Qac.
Import Q9E.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known upper_map walk awalk op_rows op_loops fold_rates fold_alive grow.
 
Definition op_quick_price:=Eval vm_compute in 139+mid_flat.
Definition op_cleanup_price:=Eval vm_compute in 31+exit_flat.
Definition op_done_exit:=Eval vm_compute in 2+(1+N.max(select_flat+5)(28+exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall (given_on root start) extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre pre_new).
Hypothesis Hot:paid_env witness_rate root start (QKD.rate_of hot_layers).
Let skip:=[84;85;240;245].
Lemma op_ranges:List.forallb (fun v=>orb (listed skip v) (List.existsb (fun a=>insideb a v) paid_ranges)) all_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive (s:state 64 F) a:List.In a paid_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s [(strlit "op",a)] ->alive_at lean_rate s dispatcher mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(most_paid _ _ _ a (is_some_eq _ _ mid_checked) Ia)as(j & Q & Le).
exact(alive_more _ _ _ _ _ (awalk_ok _ _ _ _ _ root start (op_rows_hold root start extras Given) (op_loops_hold root start) (paid_hold root start Given Pre Hot) (mid_hold root start Given Pre Hot) 200%nat _ _ _ s Q Site M H Kn) Le).
Qed.
Theorem op_opcodes s t k:reached root start frame_iteration s ->mapped s ->has_heap s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
has_heap t /\room t<=room s /\
(k+lean_rate*room t<=op_quick_price+lean_rate*room s \/(exists b j,List.In (w2n b) skip /\~cleanup_step s t k /\open_round s t b j /\k<=139+j) \/cleanup_step s t k).
Proof.
intros At M Heap Run W.
destruct(floor_room _ s t None floor_round M Heap Run eq_refl) as [Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof op_ranges as All.
destruct(classic(cleanup_step s t k)) as [Clean|NC];[right;right;exact Clean|].
destruct(frame_iteration_split s t k (proj1 M) Run W) as [Clean|(pc & u & b & j' & Pc & Byte & Go & J' & Same & K)];[contradiction|].
set(at_call:=frame_call_state (before_selection s) pc) in *;set(entry:=dispatch_entry at_call (w2w b)) in *.
destruct(frame_call_execution at_call u _ j' (proj1 M) Byte Go J') as (z & j & J & Ends);fold entry in J,Ends.
assert(Cost:k<=139+j /\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut /\alive r=true /\(has_heap z ->room t<=room z)).
{ destruct Ends as [(rv & E & U & Kj)|(exn & h & E & Handler & H & Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room (state_frame t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ E (M:mapped entry)).
pose proof(guest_quote_sound statement_steps 3 _ _ frame_handler_quote (set_var (strlit "err") exn (set_locals (locals at_call) z)) h (proj1 Mz) H) as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room (state_frame t)<=room z);rewrite Same;exact(proj1(floor_room _ (set_var (strlit "err") exn (set_locals (locals at_call) z)) u None floor_error Mz Hz Handler eq_refl)). }
destruct Cost as (Cost & r & E & Nt & Rs & Low).
destruct(listed skip (w2n b)) eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as (v & In & Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _) All (w2n b) (byte_listed b)) as Rg;cbv beta in Rg;rewrite Open in Rg;cbn [orb] in Rg.
apply List.existsb_exists in Rg as (a & Ia & Ha).
pose proof(reached_iteration_dispatch root start s t k pc (proj1 M) At Run W NC Pc) as Call.
pose proof(reached_dispatch_entry root start at_call u _ (proj1 M) Call Byte Go) as There.
assert(Kn:knows entry [(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn [rassoc] in Ry;destruct(name_eqb_spec y (strlit "op")) as [->|];[|discriminate Ry];injection Ry as <-.
unfold entry,dispatch_entry in Ly;cbn [set_locals locals] in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as <-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(insideb_sound a _ Ha). }
destruct(mid_alive entry a Ia There (M:mapped entry) (Heap:has_heap entry) Kn r z j E Nt J Rs) as [Paid Hz].
specialize(Low Hz);change(room entry) with(room s) in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change op_quick_price with(139+mid_flat);lia.
Qed.
End Round.
End QbJu.

Module Qbuf.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp QaVe.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option (N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P:list rate_row.
Variable R:list rate_row.
Fixpoint lwalk fuel (l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match (if lethal p then Some 0 else if special (alloc_row::R) p then match p with
| Seq a b=>if is_copy a then plus (Some 1) (plus (flat_part T X l a) (option_map (fun n=>n-C) (lwalk fuel (stay a l) b))) else plus (Some 1) (plus (lwalk fuel l a) (if gone l a then Some 0 else lwalk fuel (behind a l) b))
| If e a b=>let g:=flat (range l e) in plus (Some (statement_steps p)) (if snd g=?0 then lwalk fuel (refine e false l) b else if 1<=?fst g then lwalk fuel (refine e true l) a else
match lwalk fuel (refine e true l) a,lwalk fuel (refine e false l) b with Some x,Some y=>Some (N.max x y)|_,_=>None end)
| Dec x _ e q=>plus (Some (statement_steps p)) (lwalk fuel (setr x (range l e) l) q)
| DecCall x sh f args q=>plus (Some (statement_steps p)) (match rate_of R f (List.map (range l) args) with Some n=>plus (Some n) (lwalk fuel (rdrop x l) q)|None=>
if floor_ok (DecCall x sh f args panLang.Skip) then plus (option_map fst (T f (List.map (range l) args))) (option_map (fun n=>n-C*gap_of f l args) (lwalk fuel (rdrop x l) q)) else None end)
| panLang.Call kind f args=>if negb (evm_handler kind) then walk C T X P fuel l p else if writes_other_heap p then plus (Some (statement_steps p)) (plus (rate_of R f (List.map (range l) args)) (match kind with Some(_,Some(_,(_,h)))=>lwalk fuel [] h|_=>Some 0 end)) else None
| _=>flat_part T X l p end else flat_part T X l p) with Some n=>Some n|None=>flat_part T X l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->reached_row root start f args out.
Hypothesis Xs:loops_reached root start X.
Local Abbreviation alive_row:=(QaVe.alive_row C root start).


Hypothesis Ps:List.Forall (rate_holds C root start) P.
Hypothesis Rs:List.Forall alive_row R.
Lemma row_live f es n vs body ls sh (s:state 64 F) l:rate_of R f (List.map (range l) es)=Some n ->reached root start body (set_locals ls (dec_clock s)) ->mapped s ->has_heap s ->knows s l ->
extra.OPT_MMAP (eval s) es=Some vs ->lookup_code guest_table f vs=Some (body,(ls,sh)) ->alive_at C (set_locals ls (dec_clock s)) body n.
Proof.
intros Q Rb M H K V L;pose proof(ranges_args s l es K vs V) as A.
unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b sh']]|] eqn:D;[|discriminate L].
destruct(andb _ _) eqn:Cc;[|discriminate L];injection L as <- <- <-;apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh.
assert(Shp:List.map snd ps=List.map (shape_of (a:=64)) vs).
{ clear -Sh;revert vs Sh;induction ps as [|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn [map];f_equal;[assumption|apply IH;assumption]]. }
clear Sh;induction Rs as [|[g [pats k]] r Hd Hr IH];cbn [rate_of] in Q;[discriminate Q|].
destruct(name_eqb_spec f g) as [->|Df];cbn [andb] in Q;[|exact(IH Hr Q)].
destruct(QM4.fits _ pats) eqn:Ft;[|exact(IH Hr Q)];injection Q as ->.
exact(Hd ps b sh' D (set_locals _ (dec_clock s)) vs Rb M H eq_refl Shp (fits_sound _ _ _ Ft A)).
Qed.
Lemma leaf_live l p n (s:state 64 F):flat_part T X l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->alive_at C s p n.
Proof. intros Q Re M H K;destruct(flat_paid T X root start Ts Xs l p n s Q Re M K)as[B Fl];exact(alive_flat C s p n Fl M H B). Qed.
Theorem lwalk_ok fuel:forall p l n (s:state 64 F),lwalk fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->alive_at C s p n.
Proof.
induction fuel as [|fuel IH];intros p l n s Q Re M H K;[discriminate Q|cbn [lwalk] in Q].
lazymatch type of Q with (match ?w with Some _=>_|None=>_ end)=_=>destruct w as [m0|] eqn:Q0;[injection Q as ->;rename Q0 into Q|exact(leaf_live l p n s Q Re M H K)] end.
destruct(lethal p) eqn:Le.
{ injection Q as <-;destruct p;try discriminate Le;apply alive_raise;exact(proj1(negb_true_iff _)Le). }
clear Le;destruct(special (alloc_row::R) p) eqn:Sp;[|exact(leaf_live l p n s Q Re M H K)].
clear Sp;destruct p as [|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(leaf_live l _ n s Q Re M H K).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply alive_dec;intros v V Shp.
refine(IH _ _ _ _ Q (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H _);exact(knows_set s l _ _ v K (range_sound s l K _ v V)).
- destruct(is_copy p1) eqn:Cp;apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
+ destruct(lwalk fuel _ p2) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
destruct(flat_paid T X root start Ts Xs l p1 a s Qa (reached_child _ _ _ _ _ _ Re (seq_left_run p1 p2 s)) M K) as [B Fl].
apply alive_copy;[exact M|exact H|exact Fl|exact B|intros u E;exact(copy_grows s u p1 Cp M E)|intros u E Hu].
exact(IH _ _ _ _ Qc (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_stay p1 l s u K E)).
+ apply alive_seq;[exact(IH _ _ _ _ Qa (reached_child _ _ _ _ _ _ Re (seq_left_run p1 p2 s)) M H K)|intros u E Hu].
destruct(gone l p1) eqn:Gn;[destruct(gone_leaves p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re (seq_right_run p1 p2 s u E)) (mapped_preserved _ _ _ _ E M) Hu (knows_behind p1 l s u K E)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply alive_if;intros w V.
pose proof(range_sound s l K _ _ V) as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l _ w K V) as Kr;pose proof(reached_child _ _ _ _ _ _ Re (branch_run _ _ _ s w V)) as Edge.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in *.
+ apply bool_decide_spec in Z;subst w;change(w2n (n2w 0:word 64)) with 0 in Rg.
destruct(N.eqb_spec (snd (flat (range l e))) 0);[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(N.leb_spec 1 (fst (flat (range l e))));[lia|].
destruct(lwalk fuel _ p1) as [a|];[|discriminate Q];destruct(lwalk fuel _ p2) as [b|] eqn:Qb;[|discriminate Q];injection Q as <-.
exact(alive_more C _ _ _ _(IH _ _ _ _ Qb Edge M H Kr)(N.le_max_r _ _)).
+ assert(W1:1<=w2n w) by (destruct(N.eq_dec (w2n w) 0) as [Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2 (bool_decide_spec _) eq_refl) in Z;discriminate Z|lia]).
destruct(N.eqb_spec (snd (flat (range l e))) 0);[lia|].
destruct(N.leb_spec 1 (fst (flat (range l e))));[exact(IH _ _ _ _ Q Edge M H Kr)|].
destruct(lwalk fuel _ p1) as [a|] eqn:Qa;[|discriminate Q];destruct(lwalk fuel _ p2) as [b|];[|discriminate Q];injection Q as <-.
exact(alive_more C _ _ _ _(IH _ _ _ _ Qa Edge M H Kr)(N.le_max_l _ _)).
- destruct(evm_handler kind) eqn:Hk;cbn [negb] in Q;[|exact(alive_paid C s _ n(walk_ok C T X P root start Ts Xs Ps fuel _ l n s Q Re M H K))].
lazymatch type of Q with (if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q] end.
apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->);apply plus_some in Q as (a & b & Qa & Qb & ->).
apply alive_call;[exact M| |exact Pure| |].
+ intros body ls rt En;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(row_live _ _ a vs body ls rt s l Qa (reached_child _ _ _ _ _ _ Re (called_run _ _ _ s body ls rt En)) M H K V L).
+ intros dst tag key hd ->;cbn [evm_handler] in Hk;destruct(name_eqb_spec tag evm_tag);[assumption|discriminate Hk].
+ intros dst tag key hd en -> Step Me He;exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re Step) Me He (knows_none _ en)).
- apply plus_some in Q as (x0 & y0 & [= <-] & Q & ->).
assert(Cont:forall b,lwalk fuel (rdrop y l) p=Some b ->forall en,child_run (DecCall y sh f args p) s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->alive_at C en p b).
{ intros b Qb en Step Me He Oth;exact(IH _ _ _ _ Qb (reached_child _ _ _ _ _ _ Re Step) Me He (other_locals l y s en K Oth)). }
destruct(rate_of R _ _) as [a0|] eqn:Rt.
+ apply plus_some in Q as (a & b & [= <-] & Qb & ->);apply alive_bind;[exact M| |exact(Cont b Qb)].
intros body ls rt En;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(row_live _ _ a0 vs body ls rt s l Rt (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M H K V L).
+ destruct(floor_ok _) eqn:Fl;[|discriminate Q];apply plus_some in Q as (a & b & Qa & Qb & ->).
destruct(T _ _) as [[a1 ret]|] eqn:Tq;[|discriminate Qa];cbn [option_map fst] in Qa;injection Qa as <-.
destruct(lwalk fuel _ p) as [c|] eqn:Qc;[|discriminate Qb];cbn [option_map] in Qb;injection Qb as <-.
apply alive_bind_flat;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
* intros body ls rt En r t k E Nt W;pose proof En as (vs & V & L & _);rewrite (proj1 M) in L.
exact(proj1 (reached_paid root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq (reached_child _ _ _ _ _ _ Re (bound_run _ _ _ _ _ s body ls rt En)) M K eq_refl V L E Nt W)).
* intros body ls rt v z En E Fr;unfold gap_of.
destruct(name_eqb_spec f alloc_name) as [->|_];[|lia].
destruct args as [|e0 [|? ?]];try lia.
destruct(eval s e0) as [[[w]| |]|] eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev) as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(alloc_less _ s e0 w body ls rt v z M H Ev (proj1 Rg) En E). }
all:exfalso;clear -En Ev M;destruct En as (vs & V & L & _);cbn [extra.OPT_MMAP] in V;rewrite Ev in V;first[discriminate V|injection V as <-;
rewrite (proj1 M) in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _) eqn:Cc in L;[apply andb_true_iff in Cc as [_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
 
Definition next_live fuel (a:mlstring*list rng):list rate_row:=match FLOOKUP guest_table (fst a) with None=>R|Some (ps,(p,_))=>match lwalk fuel (List.combine (List.map fst ps) (snd a)) p with None=>R
| Some n=>if andb (distinct (List.map fst ps)) (Nat.eqb (List.length ps) (List.length (snd a))) then (fst a,(snd a,n))::R else R end end.
Lemma next_live_ok fuel a:List.Forall alive_row (next_live fuel a).
Proof.
unfold next_live;destruct(FLOOKUP guest_table (fst a)) as [[ps [p sh]]|] eqn:D;[|exact Rs].
destruct(lwalk fuel _ p) as [n|] eqn:Q;[|exact Rs];destruct(andb _ _) eqn:Ok;[|exact Rs];apply andb_true_iff in Ok as [Di Le];apply Nat.eqb_eq in Le.
constructor;[|exact Rs];intros ps' body sh' D' s vs Re M H Loc Sh V;cbn [fst snd] in *;rewrite D in D';injection D' as <- <- <-.
refine(lwalk_ok fuel p _ n s Q Re M H _);apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc].
Qed.
End Sound.
End Walk.
Definition fold_live C T X P fuel l R:list rate_row:=List.fold_left (fun R a=>next_live C T X P R fuel a) l R.
Lemma fold_live_ok {F:Type} root (start:state 64 F) C T X P fuel l:(forall f args out,T f args=Some out ->reached_row root start f args out) ->loops_reached root start X ->List.Forall (rate_holds C root start) P ->
forall R,List.Forall (alive_row C root start) R ->List.Forall (alive_row C root start) (fold_live C T X P fuel l R).
Proof. intros Ts Xs Ps;induction l as [|a l IH];intros R E;[exact E|unfold fold_live in *;cbn [List.fold_left];apply IH;exact(next_live_ok C T X P R root start Ts Xs Ps E fuel a)]. Qed.
End Qbuf.

Module Qbn6.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Inductive fact:=Wd|NZ|K (c:word 64).
Definition key:=(mlstring*option N)%type.
Definition zenv:=list (key*fact).
Definition cost:=option N.
Definition kexp (k:key):exp 64:=match k with (x,None)=>Var Local x|(x,Some i)=>RField i (Var Local x) end.
Definition vfact (f:fact) (v:panSem.v 64):Prop:=match f with Wd=>exists w,v=ValWord w|NZ=>exists w,v=ValWord w /\w<>n2w 0|K c=>v=ValWord c end.
Definition holds {F} (l:zenv) (s:state 64 F):=forall k f v,List.In (k,f) l ->eval s (kexp k)=Some v ->vfact f v.
Definition ieqb (a b:option N):bool:=match a,b with None,None=>true|Some x,Some y=>x=?y|_,_=>false end.
Definition keqb (a b:key):bool:=andb (name_eqb (fst a) (fst b)) (ieqb (snd a) (snd b)).
Definition weqb (a b:word 64):bool:=w2n a=?w2n b.
Lemma keqb_eq a b:keqb a b=true ->a=b.
Proof.
destruct a as[x i],b as[y j];unfold keqb;cbn [fst snd];intro H;apply andb_true_iff in H as [A B].
destruct(name_eqb_spec x y)as[->|];[|discriminate A];destruct i,j;try discriminate B;[apply N.eqb_eq in B;subst|];reflexivity.
Qed.
Lemma weqb_eq a b:weqb a b=true ->a=b.
Proof. unfold weqb;intro H;apply N.eqb_eq in H;exact(proj1 (w2n_11 _ _) H). Qed.
Lemma weqb_ne a b:weqb a b=false ->a<>b.
Proof. unfold weqb;intros H ->;rewrite N.eqb_refl in H;discriminate H. Qed.
Definition better (f g:fact):bool:=match f,g with _,Wd=>false|Wd,_=>true|NZ,K _=>true|_,_=>false end.
Fixpoint look (l:zenv) k:option fact:=match l with []=>None|(a,f)::r=>if keqb a k then match look r k with Some g=>if better f g then Some g else Some f|None=>Some f end else look r k end.
Lemma look_in l k f:look l k=Some f ->List.In (k,f) l.
Proof.
revert f;induction l as [|[a g] r IH];intros f Q;cbn [look] in Q;[discriminate Q|].
destruct(keqb a k) eqn:E;[|right;exact(IH _ Q)].
apply keqb_eq in E;subst a;destruct(look r k)as[h|];[destruct(better g h)|];injection Q as <-;first[right;exact(IH _ eq_refl)|left;reflexivity].
Qed.
Definition keyof (e:exp 64):option key:=match e with Var Local x=>Some (x,None)|RField i (Var Local x)=>Some (x,Some i)|_=>None end.
Lemma keyof_eq e k:keyof e=Some k ->e=kexp k.
Proof. destruct e as [ |[] x| |i [ |[] x| | | | | | | | | | | | | |]| | | | | | | | | | | |];try discriminate;intros [= <-];reflexivity. Qed.
Definition ef (l:zenv) (e:exp 64):option fact:=match e with panLang.Const w=>Some (K w)|panLang.Load One _=>Some Wd|_=>match keyof e with Some k=>look l k|None=>None end end.
Definition killx x (l:zenv):zenv:=List.filter (fun a=>negb (name_eqb (fst (fst a)) x)) l.
Definition guard_of (e:exp 64):option (bool*key*word 64):=match e with
| Cmp asm.Equal a (panLang.Const c)=>option_map (fun k=>(true,k,c)) (keyof a)
| Cmp asm.NotEqual a (panLang.Const c)=>option_map (fun k=>(false,k,c)) (keyof a)|_=>None end.
Definition rf e (b:bool) (l:zenv):zenv:=match guard_of e with Some (pos,k,c)=>if Bool.eqb pos b then (k,K c)::l else if weqb c (n2w 0) then (k,NZ)::l else l|None=>l end.
Definition gk e (l:zenv):option bool:=match guard_of e with Some (pos,k,c)=>match look l k with
| Some (K d)=>Some (Bool.eqb pos (weqb d c))|Some NZ=>if weqb c (n2w 0) then Some (negb pos) else None|_=>None end|None=>None end.
Section Facts.
Context {F:Type}.
Implicit Types s t:state 64 F.
Lemma ef_ok l s e f v:holds l s ->ef l e=Some f ->eval s e=Some v ->vfact f v.
Proof.
intros H Q E;unfold ef in Q.
assert(Dflt:match keyof e with Some k=>look l k|None=>None end=Some f ->vfact f v).
{ destruct(keyof e)as[k|] eqn:Ke;[|discriminate];intro L;apply keyof_eq in Ke;subst e;exact(H k f v (look_in _ _ _ L) E). }
destruct e;try exact(Dflt Q).
- injection Q as <-;cbn [eval] in E;injection E as <-;reflexivity.
- destruct s0;try exact(Dflt Q);injection Q as <-;cbn [eval] in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;cbn [mem_load mem_load_f] in E;destruct(classical_dec _) in E;[|discriminate E].
destruct(memory s w) eqn:Mw;try discriminate E;injection E as <-;eexists;reflexivity.
Qed.
Lemma kexp_same s t x i:FLOOKUP (locals s) x=FLOOKUP (locals t) x ->eval s (kexp (x,i))=eval t (kexp (x,i)).
Proof. intro E;destruct i;cbn [kexp eval];rewrite E;reflexivity. Qed.
Lemma holds_kill l s t x:holds l s ->(forall y,y<>x ->FLOOKUP (locals t) y=FLOOKUP (locals s) y) ->holds (killx x l) t.
Proof.
intros H Q [y i] f v I E;unfold killx in I;apply List.filter_In in I as [I Ne];cbn [fst] in Ne.
destruct(name_eqb_spec y x)as[->|Dy];[discriminate Ne|].
rewrite(kexp_same t s y i (Q y Dy)) in E;exact(H _ _ _ I E).
Qed.
Lemma holds_locals l s t:locals t=locals s ->holds l s ->holds l t.
Proof. intros Q H [y i] f v I E;rewrite(kexp_same t s y i ltac:(rewrite Q;reflexivity)) in E;exact(H _ _ _ I E). Qed.
Lemma holds_cons l s k f:holds l s ->(forall v,eval s (kexp k)=Some v ->vfact f v) ->holds ((k,f)::l) s.
Proof. intros H Q k' f' v [[= <- <-]|I] E;[exact(Q v E)|exact(H _ _ _ I E)]. Qed.
Lemma guard_eval s e pos k c w:guard_of e=Some (pos,k,c) ->eval s e=Some (ValWord w) ->
exists d,eval s (kexp k)=Some (ValWord d) /\(w<>n2w 0 <->(if pos then d=c else d<>c)).
Proof.
intros Q E;destruct e as [ | | | | | | | | | | |op a b| | | |];try discriminate Q;cbn [guard_of] in Q.
destruct op;try discriminate Q;destruct b as [z| | | | | | | | | | | | | | |];try discriminate Q;destruct(keyof a)as[k0|] eqn:Ke;try discriminate Q;injection Q as <- <- <-;
apply keyof_eq in Ke;subst a;cbn [eval] in E;destruct(eval s (kexp k0))as[[[d]| |]|];try discriminate E;exists d;(split;[reflexivity|]);injection E as <-;cbn [word_cmp];
(destruct(bool_decide(d=z))eqn:B;[apply bool_decide_spec in B|assert(d<>z) by(intro X;pose proof(proj2 (bool_decide_spec (d=z)) X);congruence)]);cbn [negb];
split;intro X;try assumption;try congruence;try(intro Y;vm_compute in Y;discriminate Y);try(exfalso;apply X;reflexivity).
Qed.
Lemma rf_ok l s e w:holds l s ->eval s e=Some (ValWord w) ->holds (rf e (negb (bool_decide (w=n2w 0))) l) s.
Proof.
intros H E;unfold rf;destruct(guard_of e)as[[[pos k] c]|] eqn:G;[|exact H].
destruct(guard_eval s e pos k c w G E)as(d & D & T).
destruct(bool_decide(w=n2w 0)) eqn:B;cbn [negb].
- apply bool_decide_spec in B;destruct pos;cbn [Bool.eqb].
+ destruct(weqb c (n2w 0)) eqn:Z;[|exact H];apply weqb_eq in Z;subst c;apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as <-;exists d;split;[reflexivity|intro X;apply (proj2 T X B)]].
+ apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as <-;cbn [vfact];destruct(classic(d=c))as[->|N0];[reflexivity|destruct(proj2 T N0 B)]].
- assert(Nw:w<>n2w 0) by(intro X;pose proof(proj2 (bool_decide_spec (w=n2w 0)) X);congruence);destruct pos;cbn [Bool.eqb].
+ apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as <-;cbn [vfact];rewrite(proj1 T Nw);reflexivity].
+ destruct(weqb c (n2w 0)) eqn:Z;[|exact H];apply weqb_eq in Z;subst c;apply holds_cons;[exact H|intros v V;rewrite D in V;injection V as <-;exists d;split;[reflexivity|exact(proj1 T Nw)]].
Qed.
Lemma gk_ok l s e w b:holds l s ->eval s e=Some (ValWord w) ->gk e l=Some b ->negb (bool_decide (w=n2w 0))=b.
Proof.
intros H E Q;unfold gk in Q;destruct(guard_of e)as[[[pos k] c]|] eqn:G;[|discriminate Q].
destruct(guard_eval s e pos k c w G E)as(d & D & T);destruct(look l k)as[f|] eqn:L;[|discriminate Q].
pose proof(H k f _ (look_in _ _ _ L) D)as V.
assert(R:forall P:Prop,(w<>n2w 0 <->P) ->(P ->negb (bool_decide (w=n2w 0))=true) /\(~P ->negb (bool_decide (w=n2w 0))=false)).
{ intros P I;split;intro X;destruct(bool_decide(w=n2w 0)) eqn:B;try reflexivity;exfalso.
- apply bool_decide_spec in B;exact(proj2 I X B).
- apply X,(proj1 I);intro Y;pose proof(proj2 (bool_decide_spec (w=n2w 0)) Y);congruence. }
destruct f as [| |x];[discriminate Q| |].
- destruct(weqb c (n2w 0)) eqn:Z;[|discriminate Q];injection Q as <-;apply weqb_eq in Z;subst c;destruct V as(y & [= <-] & Ny).
destruct pos;cbn [negb];[apply(proj2(R _ T));exact Ny|apply(proj1(R _ T));exact Ny].
- injection Q as <-;cbn [vfact] in V;injection V as ->;destruct(weqb x c) eqn:Z.
+ apply weqb_eq in Z;subst x;destruct pos;cbn [Bool.eqb];[apply(proj1(R _ T));reflexivity|apply(proj2(R _ T));intro X;apply X;reflexivity].
+ apply weqb_ne in Z;destruct pos;cbn [Bool.eqb];[apply(proj2(R _ T));exact Z|apply(proj1(R _ T));exact Z].
Qed.
 
Definition through (d:exp 64):option key:=match d with Op asm.Add [a;panLang.Const c]=>if w2n c <?2701131776 then keyof a else None|_=>None end.
Definition stored (l:zenv) d e:zenv:=match through d,ef l e with Some k,Some _=>(k,NZ)::l|_,_=>l end.
Lemma stored_ok l s t d e:mapped s ->holds l s ->evaluate(panLang.Store d e,s)=(None,t) ->locals t=locals s /\holds (stored l d e) t.
Proof.
intros M H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s d)as[[[a]| |]|] eqn:Ed;try discriminate E;destruct(eval s e)as[v|] eqn:Ee;[|discriminate E].
destruct(mem_stores a (flatten v) (memaddrs s) (memory s))as[m|] eqn:Ms;[|discriminate E];injection E as <-.
split;[reflexivity|].
apply(holds_locals _ s);[reflexivity|].
unfold stored;destruct(through d)as[k|] eqn:Td;[|exact H];destruct(ef l e)as[f|] eqn:Fe;[|exact H].
apply holds_cons;[exact H|intros u U].
pose proof(ef_ok l s e f v H Fe Ee)as V.
assert(Wv:exists w,v=ValWord w)by(destruct f;[exact V|destruct V as(w & -> & _);eauto|cbn in V;eauto]);destruct Wv as(w & ->).
change(flatten (ValWord w))with[panSem.Word w] in Ms;cbn [mem_stores] in Ms;unfold mem_store in Ms.
destruct(classical_dec _)as[Dom|] in Ms;[|discriminate Ms].
rewrite(proj2 M) in Dom;pose proof(proj1(QadC.domain_cell a Dom))as Low.
destruct d as [ | | | | | | | | |op es| | | | | |];try discriminate Td;cbn [through] in Td;destruct op;try discriminate Td.
destruct es as [|a0 [|[c| | | | | | | | | | | | | | |] [|]]];try discriminate Td.
destruct(N.ltb_spec (w2n c) 2701131776)as[Sm|];[|discriminate Td];apply keyof_eq in Td;subst a0.
cbn [eval extra.OPT_MMAP] in Ed;rewrite U in Ed.
destruct u as[[x]| |];try(cbn in Ed;discriminate Ed);cbn in Ed;injection Ed as <-;exists x;split;[reflexivity|intros ->].
rewrite ?WORD_ADD_0 in Low;cbn in Low;lia.
Qed.
End Facts.
End Qbn6.

Module QbqV.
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
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.

Import Qbn6.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Definition addc (c:cost) n:cost:=option_map (fun x=>x+n) c.
Definition addo (c d:cost):cost:=match c,d with Some x,Some y=>Some (x+y)|_,_=>None end.
Definition within (c:cost) B:bool:=match c with Some x=>x<=?B|None=>false end.
Definition spec:=(cost*cost)%type.
Definition zeroish (v:panSem.v 64):Prop:=v=ValWord (n2w 0) \/v=panSem.RStruct [ValWord (n2w 0);ValWord (n2w 0)].
Definition nzw (l:zenv) e:bool:=match ef l e with Some NZ=>true|Some (K c)=>negb (weqb c (n2w 0))|_=>false end.
Definition rnz (l:zenv) e:bool:=match e with panLang.RStruct [a;b]=>orb (nzw l a) (nzw l b)|panLang.RStruct _=>false|_=>nzw l e end.
Definition posts (sp:spec) sh x (l:zenv) (c:cost):list (zenv*cost):=let l':=killx x l in let f:=addo c (fst sp) in
match snd sp with None=>[(l',f)]|Some z=>match sh with
| One=>[(((x,None),K (n2w 0))::l',addc c z);(((x,None),NZ)::l',f)]
| Comb [One;One]=>[(((x,Some 0),K (n2w 0))::((x,Some 1),K (n2w 0))::l',addc c z);(((x,Some 0),NZ)::l',f);(((x,Some 1),NZ)::l',f)]
| _=>[(l',f)] end end.
Fixpoint every {A B} (g:A ->option (list B)) (xs:list A):option (list B):=match xs with []=>Some []|a::r=>match g a,every g r with Some x,Some y=>Some (List.app x y)|_,_=>None end end.
Definition infact (l:zenv) (a:key*fact):bool:=match look l (fst a),snd a with
| Some NZ,NZ=>true|Some (K c),NZ=>negb (weqb c (n2w 0))|Some (K c),K d=>weqb c d|_,_=>false end.
Definition inJ (J:list zenv) l:bool:=List.existsb (fun j=>List.forallb (infact l) j) J.
Section Walk.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Section Loop.
Variable W:zenv ->cost ->option (list (zenv*cost)).
Variable e:exp 64.
Variable st:N.
Definition jexits:list (zenv*cost):=List.map (fun j=>(rf e false j,None)) (List.filter (fun j=>match gk e j with Some true=>false|_=>true end) J).
Definition stable:bool:=List.forallb (fun j=>match gk e j with Some false=>true|_=>match W (rf e true j) None with Some ps=>List.forallb (fun b=>inJ J (fst b)) ps|None=>false end end) J.
Fixpoint unroll (u:nat) (l:zenv) (c:cost):option (list (zenv*cost)):=match u with O=>None|S u=>
let c1:=addc c st in let stop:=(rf e false l,c1) in match gk e l with Some false=>Some [stop]|g=>
match W (rf e true l) c1 with None=>None|Some ps=>
option_map (fun xs=>match g with None=>stop::xs|_=>xs end) (every (fun b=>if inJ J (fst b) then Some jexits else unroll u (fst b) (snd b)) ps) end end end.
End Loop.
Fixpoint zw fuel (l:zenv) (c:cost) (p:prog 64):option (list (zenv*cost)):=match fuel with O=>None|S fuel=>let c1:=addc c (statement_steps p) in match p with
| panLang.Skip=>Some [(l,c1)]
| Dec x _ e q=>let l':=killx x l in option_map (List.map (fun a=>(killx x (fst a),snd a))) (zw fuel (match ef l e with Some f=>((x,None),f)::l'|None=>l' end) c1 q)
| Assign Local x e=>let l':=killx x l in Some [(match ef l e with Some f=>((x,None),f)::l'|None=>l' end,c1)]
| Assign Global _ _=>Some [(l,c1)]
| panLang.Store d e=>Some [(stored l d e,c1)]
| Seq a b=>match zw fuel l c1 a with None=>None|Some ps=>every (fun x=>zw fuel (fst x) (snd x) b) ps end
| If e a b=>match gk e l with Some true=>zw fuel (rf e true l) c1 a|Some false=>zw fuel (rf e false l) c1 b
|None=>match zw fuel (rf e true l) c1 a,zw fuel (rf e false l) c1 b with Some x,Some y=>Some (List.app x y)|_,_=>None end end
| While e q=>let W:=fun l c=>zw fuel l c q in if stable W e then unroll W e (statement_steps p) 5 l c else None
| panLang.Raise _ _=>Some []
| panLang.Return e=>if orb (rnz l e) (within c1 B) then Some [] else None
| DecCall x sh f _ q=>match every (fun a=>zw fuel (fst a) (snd a) q) (posts (G f) sh x l c1) with Some ps=>Some (List.map (fun a=>(killx x (fst a),snd a)) ps)|None=>None end
| panLang.Call (Some (None,None)) f _=>Some [(l,addo c1 (fst (G f)))]
| panLang.Call (Some (Some (Local,x),h)) f _=>match FLOOKUP guest_table f with None=>None|Some (_,(_,rt))=>
match h with None=>Some (posts (G f) rt x l c1)|Some (_,(y,hd))=>match zw fuel (killx y l) (addo c1 (fst (G f))) hd with None=>None|Some ps=>Some (List.app (posts (G f) rt x l c1) ps) end end end
| _=>None end end.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Definition spec_ok f (sp:spec):Prop:=forall ps body rt,FLOOKUP guest_table f=Some (ps,(body,rt)) ->forall (vs:list (panSem.v 64)) s r t k,mapped s ->
locals s=FEMPTY |++ ZIP (List.map fst ps,vs) ->List.Forall2 (fun p v=>snd p=shape_of v) ps vs ->evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps body s=Some k ->
(forall n,fst sp=Some n ->k<=n) /\(forall z v,snd sp=Some z ->r=Some (panSem.Return v) ->zeroish v ->k<=z).
Hypothesis Gs:forall f,spec_ok f (G f).
Definition le_cost (c:cost) k (d:cost):Prop:=match d with None=>True|Some m=>exists x,c=Some x /\x+k<=m end.
Definition concl (c:cost) out r t k:Prop:=match r with
| None=>exists a,List.In a out /\holds (fst a) t /\le_cost c k (snd a)
| Some (panSem.Return v)=>zeroish v ->exists x,c=Some x /\x+k<=B
| Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Lemma le_cost_add c n k d:le_cost (addc c n) k d ->le_cost c (n+k) d.
Proof. destruct d as[m|];[|trivial];intros (x & Q & L);destruct c as[y|];[|discriminate Q];injection Q as <-;exists y;split;[reflexivity|lia]. Qed.
Lemma le_cost_base c n:le_cost c n (addc c n).
Proof. destruct c as[x|];[exists x;split;[reflexivity|lia]|exact I]. Qed.
Lemma le_cost_trans c a b d e0:le_cost c a d ->le_cost d b e0 ->le_cost c (a+b) e0.
Proof. destruct e0 as[m|];[|trivial];intros P (x & -> & L);destruct P as(y & -> & L2);exists y;split;[reflexivity|lia]. Qed.
Lemma concl_add c n out r t k:concl (addc c n) out r t k ->concl c out r t (n+k).
Proof.
destruct r as[[]|];cbn [concl];try trivial.
- intros H Z;destruct(H Z)as(x & Q & L);destruct c as[y|];[|discriminate Q];injection Q as <-;exists y;split;[reflexivity|lia].
- intros (a & I0 & H & L);exists a;split;[exact I0|split;[exact H|exact(le_cost_add _ _ _ _ L)]].
Qed.
Lemma concl_after c d a b out r t:le_cost c a d ->concl d out r t b ->concl c out r t (a+b).
Proof.
intro L;destruct r as[[]|];cbn [concl];try trivial.
- intros H Z;destruct(H Z)as(x & -> & L2);destruct L as(y & -> & L3);exists y;split;[reflexivity|lia].
- intros (x & I0 & H & L2);exists x;split;[exact I0|split;[exact H|exact(le_cost_trans _ _ _ _ _ L L2)]].
Qed.
Lemma concl_sub c out out' r t k:(forall a,List.In a out ->List.In a out') ->concl c out r t k ->concl c out' r t k.
Proof. intro I0;destruct r as[[]|];cbn [concl];try trivial;intros (a & Ia & H);exists a;split;[exact(I0 a Ia)|exact H]. Qed.
Lemma every_in {A C} (g:A ->option (list C)) xs out:every g xs=Some out ->forall a,List.In a xs ->exists o,g a=Some o /\forall b,List.In b o ->List.In b out.
Proof.
revert out;induction xs as [|x r IH];intros out Q a Ia;[destruct Ia|cbn [every] in Q].
destruct(g x)as[y|] eqn:Gx;[|discriminate Q];destruct(every g r)as[z|];[|discriminate Q];injection Q as <-.
destruct Ia as[->|Ia];[exists y;split;[exact Gx|intros b I0;apply List.in_or_app;left;exact I0]|].
destruct(IH z eq_refl a Ia)as(o & Go & S0);exists o;split;[exact Go|intros b I0;apply List.in_or_app;right;exact(S0 b I0)].
Qed.
Lemma nzw_ok l s e v:holds l s ->nzw l e=true ->eval s e=Some v ->v<>ValWord (n2w 0).
Proof.
intros H Q E;unfold nzw in Q;destruct(ef l e)as[f|] eqn:Fe;[|discriminate Q];pose proof(ef_ok l s e f v H Fe E)as V;destruct f;[discriminate Q| |].
- destruct V as(w & -> & N0);intros [= X];exact(N0 X).
- cbn in V;subst v;intros [= X];subst c;unfold weqb in Q;rewrite N.eqb_refl in Q;discriminate Q.
Qed.
Lemma rnz_ok l s e v:holds l s ->rnz l e=true ->eval s e=Some v ->~zeroish v.
Proof.
intros H Q E.
assert(One0:nzw l e=true ->(forall vs,v<>panSem.RStruct vs) ->~zeroish v) by(intros N0 S0 [Z|Z];[exact(nzw_ok l s e v H N0 E Z)|exact(S0 _ Z)]).
assert(Wd0:nzw l e=true ->forall vs,v<>panSem.RStruct vs).
{ intros N0 vs ->;unfold nzw in N0;destruct(ef l e)as[f|] eqn:Fe;[|discriminate N0];pose proof(ef_ok l s e f _ H Fe E)as V;destruct f;[discriminate N0|destruct V as(w & X & _);discriminate X|discriminate V]. }
destruct e;try exact(One0 Q (Wd0 Q)).
destruct l0 as [|a [|b [|]]];try discriminate Q;cbn [rnz] in Q.
cbn [eval extra.OPT_MMAP] in E;destruct(eval s a)as[x|] eqn:Ea;[|discriminate E];destruct(eval s b)as[y|] eqn:Eb;[|discriminate E];injection E as <-.
intros [Z|Z];[discriminate Z|injection Z as -> ->];apply orb_true_iff in Q as [Q|Q];[exact(nzw_ok l s a _ H Q Ea eq_refl)|exact(nzw_ok l s b _ H Q Eb eq_refl)].
Qed.
Lemma inJ_ok l s:holds l s ->inJ J l=true ->exists j,List.In j J /\holds j s.
Proof.
intros H Q;apply List.existsb_exists in Q as (j & Ij & Q);exists j;split;[exact Ij|].
intros k f v Ik E;pose proof(proj1(List.forallb_forall _ _) Q _ Ik)as Q0;unfold infact in Q0;cbn [fst snd] in Q0.
destruct(look l k)as[g|] eqn:L;[|discriminate Q0];pose proof(H _ _ _ (look_in _ _ _ L) E)as V;destruct g,f;try discriminate Q0.
- exact V.
- cbn in V;subst v;eexists;split;[reflexivity|];intro X;subst;unfold weqb in Q0;rewrite N.eqb_refl in Q0;discriminate Q0.
- apply weqb_eq in Q0;subst;exact V.
Qed.
 
Lemma posts_ok f sh x l c s t v k:holds l s ->shape_of v=sh ->(forall y,y<>x ->FLOOKUP (locals t) y=FLOOKUP (locals s) y) ->FLOOKUP (locals t) x=Some v ->
(forall n,fst (G f)=Some n ->k<=n) ->(forall z,snd (G f)=Some z ->zeroish v ->k<=z) ->
exists a,List.In a (posts (G f) sh x l c) /\holds (fst a) t /\le_cost c k (snd a).
Proof.
intros H Sh Oth X Fl Ze.
pose proof(holds_kill l s t x H Oth)as H'.
assert(Lf:le_cost c k (addo c (fst (G f)))) by(destruct c as[y|];[|exact I];destruct(fst (G f))as[n|];[|exact I];exists y;split;[reflexivity|specialize(Fl n eq_refl);lia]).
assert(Lz:forall z,snd (G f)=Some z ->zeroish v ->le_cost c k (addc c z)) by(intros z Q Z;destruct c as[y|];[|exact I];exists y;split;[reflexivity|specialize(Ze z Q Z);lia]).
assert(Plain:exists a,List.In a [(killx x l,addo c (fst (G f)))] /\holds (fst a) t /\le_cost c k (snd a)) by(eexists;split;[left;reflexivity|split;[exact H'|exact Lf]]).
unfold posts;destruct(snd (G f))as[z|] eqn:Sz;[|exact Plain].
destruct sh as [|shs|nm];[| |exact Plain].
- destruct v as[[w]| |];try discriminate Sh;destruct(classic(w=n2w 0))as[->|Nw].
+ eexists;split;[left;reflexivity|split;[|exact(Lz z eq_refl (or_introl eq_refl))]].
apply holds_cons;[exact H'|intros u U;cbn [kexp eval] in U;rewrite X in U;injection U as <-;reflexivity].
+ eexists;split;[right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn [kexp eval] in U;rewrite X in U;injection U as <-;exists w;split;[reflexivity|exact Nw]].
- destruct shs as [|[| |] [|[| |] [|]]];try exact Plain.
destruct v as[|vs|];try discriminate Sh;destruct vs as [|v1 [|v2 [|]]];try discriminate Sh;injection Sh as S1 S2.
destruct v1 as[[a]| |];try discriminate S1;destruct v2 as[[b]| |];try discriminate S2.
destruct(classic(a=n2w 0))as[->|Na];[destruct(classic(b=n2w 0))as[->|Nb]|].
+ eexists;split;[left;reflexivity|split;[|exact(Lz z eq_refl (or_intror eq_refl))]].
apply holds_cons;[apply holds_cons;[exact H'|]|];intros u U;cbn [kexp eval] in U;rewrite X in U;cbn in U;injection U as <-;reflexivity.
+ eexists;split;[right;right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn [kexp eval] in U;rewrite X in U;cbn in U;injection U as <-;exists b;split;[reflexivity|exact Nb]].
+ eexists;split;[right;left;reflexivity|split;[|exact Lf]].
apply holds_cons;[exact H'|intros u U;cbn [kexp eval] in U;rewrite X in U;cbn in U;injection U as <-;exists a;split;[reflexivity|exact Na]].
Qed.
End Sound.
End Walk.
End QbqV.
