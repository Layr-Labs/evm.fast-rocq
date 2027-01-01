From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0155 ProofBatch0161 ProofBatch0169 ProofBatch0006 ProofBatch0162 ProofBatch0163 ProofBatch0019 ProofBatch0003 ProofBatch0012 ProofBatch0011 ProofBatch0040 ProofBatch0002 ProofBatch0035 ProofBatch0009 ProofBatch0010 ProofBatch0013 ProofBatch0001 ProofBatch0047 ProofBatch0054 ProofBatch0055 ProofBatch0046 ProofBatch0021 ProofBatch0036 ProofBatch0029 ProofBatch0067 ProofBatch0071 ProofBatch0051 ProofBatch0025 ProofBatch0023 ProofBatch0026 ProofBatch0039 ProofBatch0018 ProofBatch0034 ProofBatch0074 ProofBatch0004 ProofBatch0024 ProofBatch0044 ProofBatch0020 ProofBatch0041 ProofBatch0043 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0068 ProofBatch0120 ProofBatch0119 ProofBatch0154 ProofBatch0005 ProofBatch0014 ProofBatch0017 ProofBatch0063 ProofBatch0156 ProofBatch0157 ProofBatch0015 ProofBatch0042 ProofBatch0022 ProofBatch0045 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0151 ProofBatch0164 ProofBatch0061 ProofBatch0053 ProofBatch0028 ProofBatch0075 ProofBatch0056 ProofBatch0058 ProofBatch0091 ProofBatch0077 ProofBatch0062 ProofBatch0088 ProofBatch0082 ProofBatch0089 ProofBatch0057 ProofBatch0069 ProofBatch0070 ProofBatch0086 ProofBatch0076 ProofBatch0038 ProofBatch0037 ProofBatch0032 ProofBatch0090 ProofBatch0183 ProofBatch0130 ProofBatch0079 ProofBatch0078 ProofBatch0059 ProofBatch0060 ProofBatch0134 ProofBatch0139 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0128 ProofBatch0125 ProofBatch0085 ProofBatch0135 ProofBatch0140 ProofBatch0052 ProofBatch0073 ProofBatch0080 ProofBatch0118 ProofBatch0141 ProofBatch0142 ProofBatch0129 ProofBatch0147 ProofBatch0126 ProofBatch0148 ProofBatch0149 ProofBatch0113 ProofBatch0111 ProofBatch0106 ProofBatch0049 ProofBatch0072 ProofBatch0117 ProofBatch0095 ProofBatch0050 ProofBatch0158 ProofBatch0172 ProofBatch0186 ProofBatch0176 ProofBatch0184 ProofBatch0165 ProofBatch0159 ProofBatch0171 ProofBatch0160 ProofBatch0093 ProofBatch0105 ProofBatch0167 ProofBatch0008 ProofBatch0174 ProofBatch0170 ProofBatch0175 ProofBatch0177 ProofBatch0132 ProofBatch0133 ProofBatch0103 ProofBatch0104 ProofBatch0112 ProofBatch0185 ProofBatch0064 ProofBatch0066 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0131 ProofBatch0124 ProofBatch0116 ProofBatch0144 ProofBatch0136 ProofBatch0143 ProofBatch0096 ProofBatch0101 ProofBatch0127 ProofBatch0102 ProofBatch0084 ProofBatch0099 ProofBatch0100 ProofBatch0098 ProofBatch0097 ProofBatch0122 ProofBatch0121 ProofBatch0109 ProofBatch0178 ProofBatch0108 ProofBatch0123 ProofBatch0081 ProofBatch0092 ProofBatch0180 ProofBatch0168 ProofBatch0083 ProofBatch0181 ProofBatch0179 ProofBatch0182 ProofBatch0094 ProofBatch0166 ProofBatch0173 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps crepSem crepProps loopSem loopProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters SourceAllocation SourceDeclarations BaselineCompiler SourceFacts BackendConfigFacts MachineConfigCorrect BaselineArtifactLayout.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.Baseline Require Submission SubmissionFacts Artifacts BootstrapCopyChecked BootstrapInstalledMemory NativeEntryResources PackedWordMemory InstallationDomains SourceMemoryInstallation BootstrapMemory BaselineCertificate.
From Stdlib Require List Lia Relations ZArith Setoid.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof stack_rawcallProof stack_allocProof stack_namesProof stack_to_labProof word_gcFunctions lab_filterProof backendProof word_simpProof data_to_word_gcProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_to_targetProof.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_rawcall word_to_stack stack_remove stack_names stack_to_lab backend bvl_to_bvi labLang stack_alloc data_to_word word_to_word lab_to_target wordConvs.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendWords Stack WordPipeline CompilerConfig RawCalls StackAllocation StackRemoval StackNames Sections Frontend.
From Galette.cakeml.compiler.backend.semantics Require wordSem stackSem stackProps labSem targetSem labProps backendProps targetProps.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require state_rel gc comp_semantics.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require basic.
From InitE.Target Require RegisterNameFacts Configuration.
From Galette.cakeml.semantics.proofs Require semanticsProps.
Module QeuM.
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
Import QQ QJ Qcg QeC Qfo QLI QdjX QiA QlQ Qdjl Qdjm Qpk.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdVR QdXh QnT.
Definition reef_rows:=known(setters|+ (strlit "htab_del",1255862677366)) [].
Definition reef_loops:=Y9e(fun _ _ _=>None).
Definition rollback_rows:=YfW lean_rate reef_rows reef_loops[]200(List.firstn 4 tab_names) [(strlit "htab_grow",([top],0))].
Definition rollback_quote p:=awalk lean_rate reef_rows reef_loops[]rollback_rows 200[]p.
Definition pass_fee:=Eval vm_compute in match rollback_quote journal_body with Some n=>n|None=>0 end.
Print pass_fee.
Lemma quote_checked:awalk lean_rate reef_rows reef_loops[]rollback_rows 200[]journal_body=Some pass_fee.
Proof. vm_compute;reflexivity. Qed.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma reef_valid:holds root start reef_rows.
Proof.
apply fine_rows,known_ok;[|constructor].
refine(YlX _ _ _ _ _ _(Yl5c F)del_declared _).
exact(@restore_lookup_env F _ _ _ _ _ del_declared ltac:(vm_compute;reflexivity)).
Qed.
Lemma loops_valid:YAs root start reef_loops.
Proof. apply YkUi,Yl48;intros l e q n Q;discriminate. Qed.
Lemma rollback_valid:List.Forall(Ybs lean_rate root start)rollback_rows.
Proof.
unfold rollback_rows;apply YG9;[exact reef_valid|exact loops_valid|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque rollback_rows journal_body awalk pass_fee reef_rows reef_loops.
Lemma rollback_alive s:reached root start journal_body s ->mapped s ->has_heap s ->Ycl lean_rate s journal_body pass_fee.
Proof.
intros R M H;refine(YkZe lean_rate reef_rows reef_loops[]rollback_rows root start reef_valid loops_valid(List.Forall_nil _)rollback_valid 200%nat journal_body[]pass_fee s quote_checked R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End QeuM.
Module QeuN.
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
Import Qab QaZp QaM QaX QaQ Qx2 Qat QaCs.
Import QN QT QJ Qem QeN Qso Qwq QsZ QPV QdJH Qfl.
Import QbY QdJG QdJI Qhj Qa8 FrameIterationWork QG.
Import QU QcL QQ QnT Qb0F QaE Qazk Qazl Qb0D ProtectedGlobal QbM.
Import Q49 QdLB Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdjX QiA QdXh QeuM.
Import Lia.
Local Opaque restore_pass pass_fee.
Theorem reef_loop {F} root(start s:state 64 F):reached root start YAu s ->mapped s ->has_heap s ->YdR lean_rate s YAu(restore_pass+4+(4+pass_fee)*Yx0 s).
Proof.
intros At M Hp.
refine(paid_early_exit lean_rate root start journal_guard journal_body(fun st n=>n=Yx0 st)pass_fee restore_pass _ _ _(Yx0 s)s At M Hp eq_refl).
- apply Yri;[vm_compute;reflexivity|].
intros x r t k _;exact(@YdY F _ restore_lookup_env _ _ restore_pass_checked x r t k).
- intros x r t k R Map Heap E[->| ->]W.
+exact(proj1(rollback_alive root start x R Map Heap None t k E ltac:(discriminate)W eq_refl)).
+exfalso;exact(YiM journal_body eq_refl x t _ E).
- intros st n v res u _ Map ->Guard Nz Pos Run Nt.
assert(Positive:0<Yx0 st).
{ destruct(Yapn st v Guard Nz)as(snap&len&S&L&Less);unfold Yx0,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(YiM journal_body eq_refl(dec_clock st)u _ Run).
+exists(Yx0 u);split;[exact(Yapo(dec_clock st)u v Map Guard Nz Run)|reflexivity].
Qed.
Definition loop_fee:=restore_pass+4+(4+pass_fee)*YbQ.
Definition reef_fee:=Eval vm_compute in 1+(loop_fee+2).
Print reef_fee.
Theorem reef_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in evaluate_decls before guestAst=Some initial ->mapped start ->Ybt lean_rate QG.entry_call start(Yh guestFn_state_restore)reef_fee.
Proof.
intros start Decl M.
change(Ybt lean_rate QG.entry_call start(Seq YAu(panLang.Return(Const(n2w 0)))) (1+(loop_fee+2))).
apply paid_seq.
2:{ apply Yri;[vm_compute;reflexivity|].
intros x r t k _;refine(@YdY F _ restore_lookup_env _ _ _ x r t k);vm_compute;reflexivity. }
intros s At Ms Hs;destruct(YeZy before initial Decl)as(Count&Cap).
destruct(YeZt start(proj1 M)Count)with(p:=YAu)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(Year start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(Yeaj start u(proj1 M)R).
- exact At.
- intros r t k E G W;destruct(reef_loop _ _ _ At Ms Hs r t k E G W)as[B H].
split;[|exact H]. eapply N.le_trans;[exact B|]. unfold loop_fee;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact(remaining_capacity s n C Le).
Qed.
End QeuN.
Module QeuO.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h QdaF QdMN.
  Import QdjW QdjU.
Definition lean_rate:N:=2000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YtU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YAs root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Import QdjX.
Definition direct_digits:=least(known(YbL nil)sharp_rows) (known(fst YRy) (snd YRy)).
Definition direct_cost:=Eval vm_compute in tier lean_rate direct_digits no_loops 100[] (Yh guestFn_pre_modexp).
Print direct_cost.
Lemma direct_exp {F} root(start:state 64 F):Ybt lean_rate root start(Yh guestFn_pre_modexp)modexp_paid.
Proof.
refine(grown_paid root start direct_digits _ _ _ _).
- apply least_holds;[exact(Yhp root start[] (List.Forall_nil _))|]. apply fine_rows;apply known_ok;exact(proj1(YlEb F))||exact(proj2(YlEb F)).
- vm_compute;reflexivity.
Qed.
End QeuO.
Module QeuP.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qav QbW QG2 QaW QHj QG Qdg QiB QaH.
Import words.
Import finite_map.
Import panSem panProps.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qaj QaW QaX Qa5 Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import option.
Import asm.
Import list.
Import alist.
Import Qaq.
Import QaW QgE.
Import Qd7 QaX QcT Qa5 Q8P.
Import Qgk Q5r Qpm QN QU Qaj QaH QJ QfF QbX Qaf QG QbW.
Import Parameters SourceSemantics.
Import QbQp QkY Qdg QbW QaEv QaEz Qab.
Import Qgk QBz Qpm Qd7 Q8P Q5r QY QN QT QJ Qav Qaq QcT QaH QG Qak Qdk Qaf QU QiB QaW QgE QbX QaM Qaj.
Import SourceSemantics Parameters.
Import Qgk Qdg QaM QfF Qaj QaH Q0u QaEz QCX Qaci Q6p QcT Qav Qas Qat Qa9 QaT QG QJ Qaf QY QU QT QN Qawp QdO QUI QfA Qab QaQ Qaq QyN QbX Qa5 Qap Qmv.
Import ffi.
Import QAw QU.
Import FrameIterationWork QeG QgE.
Import Qww Qa7 Qa2 Qa3.
Import ProtectedGlobal.
Import Qaj Qab QaH Qaf QG Qak Qaq Qdk QbW QiB Qdx Qap Qav QY Qdg QJ QT QN QyN QHK QCX.
Import QaX QbP1 Q6p QbQp Qap Qeng QaW QcT Qbw QG.
Import QYM QbQp QaX QbP1 Qens Qd7.
Import panLang.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yms0 mark allowed:Prop:=mark system_body=false/\excludes_site(Yiw mark allowed)(fun _=>true)system_body=true.
Lemma sys_code {F}(start sys:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->panSem.code sys=Yi.
Proof. intros C Top;exact(YN _ _ C _ _ Top). Qed.
Lemma Yms1 {F} mark parent(start sys s:state 64 F)q:Yq5 mark parent ->Yms0 mark(YjT mark) ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys q s ->mark q=true ->exists x,reached system_body sys parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_) (Off&Initial)C Top At M.
destruct(Ygm mark _ _ D P system_body sys s q(sys_code _ _ C Top)Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top R)Matched)as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):Prop:=match ds with|[]=>True|d::rest=>match descend d p with Some q=>Yms0(YLk rest mark) (YjT(YLk rest mark)) /\route_off rest mark q|None=>False end end.
Theorem Yms2 {F} ds mark body goal(start sys last:state 64 F):unique_route ds mark body goal ->route_off ds mark body ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys goal last ->exists entry,reached system_body sys body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H O C Top R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;cbn[route_off]in O;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail);destruct O as(O1&O2).
destruct(IH b Tail O2 C Top R)as(u&At&Steps).
destruct(Yms1 _ _ start sys _ _ Parents O1 C Top At(YbRI _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Theorem Yms3 {F} mark fn body arg sites(start sys en:state 64 F):YbSS mark fn body arg sites ->Yms0 mark Ymx ->panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys body en ->exists p s m,List.In p sites/\reached system_body sys p s/\Ya s arg m/\Ya en(strlit "msg")m/\Yx en=Yx s/\reached p s body en.
Proof.
intros((D&P) &Header&_&_&Fn&Only&Args) (Off&Initial)C Top R;pose proof(sys_code _ _ C Top)as Cs.
destruct(Ygm _ _ _ D P system_body sys en body Cs Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbSO in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top At)Marked)as Member;change(List.In p(YUT fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ Cs _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(YfI v(eq_sym Sh))as(m& ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yms4 {F}(start sys en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ya4 en ->exists prep,reached system_body sys preparation prep/\reached preparation prep Ya4 en/\ Yx en=Yx prep.
Proof.
intros C Top Site;pose proof(sys_code _ _ C Top)as Cs;destruct depth_origins as((D&P) &Only).
destruct(Ygm _ _ _ D P system_body sys en Ya4 Cs eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybqw p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top Seen)Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Yms1 _ _ start sys _ _ A(conj eq_refl eq_refl)C Top Seen eq_refl)as(u5&P5&X5).
destruct(Yms1 _ _ start sys _ _ B(conj eq_refl eq_refl)C Top P5 eq_refl)as(u6&P6&X6).
destruct(Yms1 _ _ start sys _ _ D1(conj eq_refl eq_refl)C Top P6 eq_refl)as(u7&P7&X7).
destruct(Yms1 _ _ start sys _ _ E(conj eq_refl eq_refl)C Top P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|split].
- refine(reached_child _ _ _ _ _ _ _ Edge).
refine(reached_child _ _ _ _ _ _ _ X5).
refine(reached_child _ _ _ _ _ _ _ X6).
refine(reached_child _ _ _ _ _ _ _ X7).
exact(reached_child _ _ _ _ _ _(reached_root _ _)X8).
- assert(G5:Yx s=Yx u5)by(unfold YbAa in X5;inversion X5;subst;reflexivity).
assert(G6:Yx u5=Yx u6)by(unfold YbAb in X6;inversion X6;subst;reflexivity).
assert(G7:Yx u6=Yx u7).
{ pose proof(YN _ _ Cs _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
unfold YbAc in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Yg3q _ _ _ H)end. }
assert(G8:Yx u7=Yx u8)by(inversion X8;subst;reflexivity).
change(Yx s=Yx u8);now rewrite G5,G6,G7,G8.
Qed.
Theorem Yms5 {F}(start sys depth:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys Ya4 depth ->exists prep o ls rt child t msg,reached system_body sys preparation prep/\ reached preparation prep Ya4 depth/\Yx depth=Yx prep/\ reached system_body sys root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ prep=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg.
Proof.
intros C Top At;pose proof(sys_code _ _ C Top)as Cs;destruct(Yms4 start sys depth C Top At)as(prep&P&ToD&Same).
destruct preparation_origins as(_&Mid&Upper);destruct checked_child_restore_parents as(_&_&_&_&_&_&_&_&First).
destruct(Yms1 _ _ start sys _ _ First(conj eq_refl eq_refl)C Top P eq_refl)as(v&Pv&Ev).
unfold QbW.after_open_site in Ev;inversion Ev;subst.
destruct(Yms1 _ _ start sys _ _ Mid(conj eq_refl eq_refl)C Top Pv eq_refl)as(w&Pw&Ew).
unfold YQY in Ew;inversion Ew;subst.
match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
destruct(Yms1 _ _ start sys _ _ Upper(conj eq_refl eq_refl)C Top Pw eq_refl)as(o&Ro&Edge).
pose proof(YN _ _ Cs _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YedH o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNk YQY=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst;match goal with Sh:shape_of ?v=One|- _=>destruct(YfI v Sh)as(child& ->)end.
match goal with E:evaluate(Yf3,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?z),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>exists(set_var(strlit "child")(ValWord child)(set_locals(locals o)z)),o,ls,rt,child,z,msg end.
split;[exact P|split;[exact ToD|split;[exact Same|split;[exact Ro|split;[assumption|split;[assumption|auto]]]]]].
Qed.
Theorem Yms6 {F}(start sys x:state 64 F)msg:panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys root_open x ->Ya x(strlit "msg")msg ->exists en,reached system_body sys Ycq en/\Ya en(strlit "msg")msg/\Yx x=Yx en/\reached Ycq en root_open x.
Proof.
intros C Top Site Msg;pose proof(sys_code _ _ C Top)as Cs;destruct root_parent_chain as(A&B&D&G).
destruct(Yms1 _ _ start sys _ _ A(conj eq_refl eq_refl)C Top Site eq_refl)as(s1&At1&E1).
destruct(Yms1 _ _ start sys _ _ B(conj eq_refl eq_refl)C Top At1 eq_refl)as(s2&At2&E2).
destruct(Yms1 _ _ start sys _ _ D(conj eq_refl eq_refl)C Top At2 eq_refl)as(s3&At3&E3).
destruct(Yms1 _ _ start sys _ _ G(conj eq_refl eq_refl)C Top At3 eq_refl)as(en&At&E).
assert(Path:reached Ycq en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run(Seq YbR1 YbQz)en YbQz s3)in E.
inversion E;subst;match goal with R:evaluate(YbR1,_)=(None,_) |- _=>apply YbR5 in R;subst end.
unfold YbQz in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as<- end.
unfold YbQy in E2;inversion E2;subst;unfold YbQx in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold Ya in Msg|-*;cbn[set_locals set_var locals]in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
  Definition Yms7(p:prog 64):=match p with DecCall _ _ f _(Dec _ _ _ _)=>bool_decide(f=strlit "process_message_call")|_=>false end.
Definition Yms8(f:funname):=negb(existsb(fun n=>bool_decide(f=n))YDi).
Example invoke_outside:forallb(YaD Yms7 Yms8)(functions guestAst)=true/\ excludes_site Yms7 Yms8 system_body=true/\Yms7 YcT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yms9 {F}(sys s:state 64 F):panSem.code sys=Yi ->~reached system_body sys YcT s.
Proof. destruct invoke_outside as(A&B&M);intros C R;pose proof(YaR _ _ A _ _ _ _ C B R)as Bad;rewrite M in Bad;discriminate Bad. Qed.
Lemma YmsA {F}(start sys en:state 64 F):panSem.code start=Yi ->reached QG.entry_call start system_body sys ->reached system_body sys YcL en ->exists depth,reached system_body sys Ya4 depth/\reached Ya4 depth YcL en.
Proof.
intros C Top At;pose proof(sys_code _ _ C Top)as Cs;destruct delegation_body_origin as(Decl&Parents);destruct delegation_call_checked as(Way&Only).
destruct(Ygm YfAU(fun _=>false)Yg03 Decl Parents system_body sys en YcL Cs eq_refl eq_refl At eq_refl)as(site&caller&Prior&Edge& [No|(f&args&ls&rt&Tag&Here&Call&Eq)]);[discriminate No|].
assert(Inv:Yd2K site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Tag).
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Top Prior)Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct(Yms2 _ _ _ _ start sys caller Way ltac:(vm_compute;repeat split;reflexivity)C Top Prior)as(depth&Rd&Steps).
exists depth;split;[exact Rd|].
exact(reached_child _ _ _ _ _ _(YdD _ _ _ _ _ Steps)Edge).
Qed.
End QeuP.
Module QeuQ.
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
Import Qat Qa9 QZ QaQ QaM QY QJ Qab QQ Qac QvP Qh5 Qaf.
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
Import Qsj QlT Qyj Qaw Qah QGg QFF QSB QvG QbL QaI QY.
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
Import QG QN Qai QQ QZ QaM QcJ QJ Qab Qaw Qah Qac Qsj Q8z QJ3 QDo QvG QTO QeW.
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
Import Qby QaQ QdO Qah QQ QG QN QJ Qaf QY QaT Qat Qas QZ Qab QU Qac ProtectedGlobal Qaw QT Qaj QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J QT6 QaG Qavb Qavn Qa9 QhA Qdc QgW Qdf QhI QgP QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qej QrC Qcy Qb6 QbL QTO Qai QaI QdOt QdOu.
Open Scope N_scope.
Import Qenj Qenk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QZ QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qah QU Qaw QaX Qg6 Qd7 QY QaI Qmv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QZ QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qah QU Qaw QzZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QZ QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qah QU Qgk QaI QaG QzZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QZ QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qah QU Qaw QaX Qg6 Qd7 QbQt QaNl QaKu QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qof QZ QgE QJ Qaf QG Qaj QQ QN QT Qac QfF QbX Qah QU Qaw QaX Qg6 Qd7 QY QaI Qmv.
Import alignment.
Import Qap Qd7 Qg6 QaNl QaX QbQt Qof Qgk Q6p QaH QyN Qch QaG QzZ QaI QaKu QgE QeuP.
Import panLang.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YmsB input ctxt s0 k sys o msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmiZ start lower ->reached QG.entry_call start system_body sys ->reached system_body sys root_open o ->lower<=clock o ->Ya o(strlit "msg")msg ->exists te,YhR o msg te.
Proof.
intros D start U P Created Top Ro Time Omsg.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yms6 start sys o msg C Top Ro Omsg)as(en&Ren&Men&Gen&Path).
destruct(Yms3 _ _ _ _ _ start sys en process_callers(conj eq_refl eq_refl)C Top Ren)as(site&w&m&I&Rw&Mw&Me&Gw&Pw).
unfold Ya in Me,Men;rewrite Men in Me;injection Me as<-.
assert(Data:Yx o=Yx w)by exact(eq_trans Gen Gw).
pose proof(Yas _ _ _ _ Pw);pose proof(Yas _ _ _ _ Path).
destruct I as[<-|[<-|[]]].
{ destruct(Created w msg(reached_trans _ _ _ _ _ _ Top Rw)ltac:(lia)Mw)as(te&Empty).
exists te;unfold YhR,Yl in*;rewrite(f_equal fst Data:memory o=memory w);exact Empty. }
destruct(Yms2 _ _ _ _ start sys w ordinary_route_checked ltac:(vm_compute;repeat split;reflexivity)C Top Rw)as(e&Re&Route).
destruct(Yms3 _ _ _ _ _ start sys e route_callers(conj eq_refl eq_refl)C Top Re)as(c&sc&m&I&Rc&Mc&Msg&Gc&Pc).
pose proof(reached_trans _ _ _ _ _ _ Top Re)as Re0;pose proof(reached_trans _ _ _ _ _ _ Top Rc)as Rc0.
pose proof(YcTH _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YN _ _ C _ _ Re0)Route)as L.
unfold Ya in Mw,Msg;rewrite Mw,Msg in L;injection L as ->.
destruct I as[<-|[<-|[]]].
- apply(Yg3x input ctxt s0 k sc e w o _ lower D U P Rc0);[|exact Mc|exact Re0|exact Msg|exact Gc|exact Route|exact(f_equal fst Data)].
pose proof(YcIE _ _ _ _ _ _ _(reached_root _ _)Route)as Steps.
pose proof(Yas _ _ _ _ Pc);pose proof(Yas _ _ _ _ Steps);lia.
- exfalso;exact(Yms9 sys sc(YN _ _ C _ _ Top)Rc).
Qed.
Theorem YmsC input ctxt s0 k sys en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YmiZ start(lower+1) ->reached QG.entry_call start system_body sys ->lower<=clock en ->~reached system_body sys YcL en.
Proof.
intros D start U P Created Top Time At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj C(YQ _ _ _ D)).
destruct(YmsA start sys en C Top At)as(depth&Rdepth&Tail).
pose proof(QaI.Yas _ _ _ _ Tail)as T2.
destruct(Yms5 start sys depth C Top Rdepth)as(prep&o&ls&rt&child&t&m&Prep&Path&Same&Ro&Enter&Run& -> &Named).
assert(T:lower<=clock t)by(pose proof(Yas _ _ _ _ Path)as L;change(clock depth<=clock t)in L;lia).
change(Yx depth=Yx t)in Same.
pose proof(reached_trans _ _ _ _ _ _ Top Ro)as Ro0.
destruct(Y3K input ctxt s0 k o ls rt t child lower D U P Ro0 Enter Run T)as(_&Fr&Ev&_).
assert(G:globals depth=globals t)by exact(f_equal snd Same).
assert(Mt:memory depth=memory t)by exact(f_equal fst Same).
assert(Active:YF depth child)by(unfold YF;rewrite G;exact Ev).
pose proof(YY6 _ _ _ Run)as Step;change(clock t<clock o-1)in Step.
destruct(YmsB input ctxt s0 k sys o m(lower+1)D U P Created Top Ro ltac:(lia)Named)as(te&Empty).
destruct(Yd2H input ctxt s0 k o ls rt t child lower D U P Ro0 Enter Run T m te Named Empty)as(Link&_&_&Ct&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Top Rdepth))as Md.
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Md);apply(Qbr.Ycr depth child _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(YfAW depth en child m Md Active Cells ltac:(unfold Yl in*;rewrite Mt;exact Link)Tail)as(te' &c&T' &C' &Ne).
unfold Yl in*;rewrite Mt in T',C';rewrite Ct in T';injection T' as<-;rewrite Zero in C';injection C' as<-;exact(Ne eq_refl).
Qed.
Theorem YmsD:covered_starts(fun _ _ s0 k=>forall sys en,reached QG.entry_call(set_clock k s0)system_body sys -> ~reached system_body sys YcL en).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k+2);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(Yvd input ctxt s0(k+2) (0+1+1)D U1 P1 Seeds1)as Systems1.
intros sys en Top At.
refine(YmsC input ctxt s0(k+2) (Ycw 2 sys) (Ycw 2 en) (0+1)D U1 P1 _(Yg3 2 _ _ _ _ Top)_(Yg3 2 _ _ _ _ At)).
- intros x msg Rx Tx Nx;exact(Ymic input ctxt s0(k+2) (0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx).
- change(0+1<=clock en+2);lia.
Qed.
End QeuQ.
Module QeuR.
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
Import QN QT QaQ QJ QY QG QaT Qlc QbY QaF1 QiF Qay Qab.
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
Import QN QT QG QY Qem QeN Qcl Qcn Qfl QJ Qcg Qff.
Import QdOx QdPO Qjq QjS QdKq Qcl Qfl QJ Qv8.
Import Q49 QcR Qcn FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QeoU Qeu2 QdcF QeuH QaH QcZ QeoS.
Import QFv QjS QdjX Qjq QCZ.
Import QdcF QeoU.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation creation_body:=(Yh guestFn_process_create_message).
Local Abbreviation call_body:=(Yh guestFn_process_message_call).
Section AtCost.
Variables frames_total done_charge:N.
Definition YmsE:=(strlit "state_restore",QdXh.capped_restore_price)::QdqU.Ylca.
Local Abbreviation flat_env:=(Yjj YmsE).
Definition YmsF:=(strlit "state_restore",QFh.YIf)::YmsE.
Definition YmsG d:list(mlstring*N):=[(strlit "state_restore",Qeu5.reef_fee);(strlit "pre_modexp",QeoR.modexp_paid);(strlit "run_frames",frames_total);(strlit "set_delegation",d)].
Definition YmsH l v:option N:=option_map worst(way_spine v(YJX[]flat_env)flat_env(Ybh l)6%nat creation_body).
Definition YmsI l:option N:=match Ymjq(Yjj YmsF) []Yjy with Some v=>YmsH l v|None=>None end.
Definition rows_of d:option(list(mlstring*N)):=match row_table[]flat_env(YmsG d) [strlit "depth0_prepare"]with None=>None|Some l0=>match Ymrx YmsE l0 done_charge with None=>None|Some m=>let l1:=(strlit "process_message",m)::l0 in match YmsI l1 with None=>None|Some c=>let l2:=(strlit "process_create_message",c)::l1 in match Ymjq flat_env l2 call_body with None=>None|Some q=>Some((strlit "process_message_call",q)::l2)end end end end.
Example Yggn:QeoV.stop_at 6%nat creation_body=Yjy.
Proof. reflexivity. Qed.
Lemma restore_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "state_restore"))=Some(Yh guestFn_state_restore).
Proof. vm_compute;reflexivity. Qed.
Lemma port_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. vm_compute;reflexivity. Qed.
Section Rows.
Context {F:Type} (root:prog 64) (start0 x:state 64 F).
Hypothesis Top:reached QG.entry_call start0 root x.
Hypothesis Once:Ymrd start0.
Hypothesis Done:QeuI.done_rounds QeoR.lean_rate start0 done_charge.
Hypothesis G:List.Forall(YaW root x)YmsE.
Hypothesis Frames:Ybt QeoR.lean_rate root x(Yh guestFn_run_frames)frames_total.
Hypothesis Restore:Ybt QeoR.lean_rate root x(Yh guestFn_state_restore)Qeu5.reef_fee.
Hypothesis Tail:forall u,reached root x Yjy u ->YbZ Yjy u(Yh guestFn_state_restore)QFh.YIf.
Local Opaque exit_price YJX Ybh Yjj exit_quote Ymrx way_spine Ymjq row_table.
Lemma YmsJ l c:YcM QeoR.lean_rate root x(Ybh l) ->YmsI l=Some c ->Ybt QeoR.lean_rate root x creation_body c.
Proof.
intros R Q;unfold YmsI in Q;destruct(Ymjq _[]Yjy)as[v|]eqn:Qv;[|discriminate Q].
unfold YmsH in Q;destruct(way_spine _ _ _ _ _ _)as[o|]eqn:Qo;[|discriminate Q];injection Q as<-.
pose proof(YBK root x YmsE G)as E.
refine(YlJG QeoR.lean_rate root x creation_body o(Ymrw v _ _ _ QeoR.lean_rate root x(YUx root x[]flat_env E(List.Forall_nil _))E R 6%nat creation_body o Qo _)).
rewrite Yggn;intros u Ru Mu Hu.
assert(Gt:List.Forall(YaW Yjy u)YmsF).
{ apply List.Forall_cons;[refine(QdPb.put_given _ _ _ _ _ _(Tail u Ru));vm_compute;reflexivity|exact(Ymk2 _ _ _ _ _ Ru G)]. }
exact(Ymk0 QeoR.lean_rate Yjy u _[]Yjy v(YBK _ _ _ Gt) (QdPb.YktH _ _ _)Qv u(reached_root _ _)Mu Hu).
Qed.
Lemma put_row l f body n:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some body ->YcM QeoR.lean_rate root x(Ybh l) ->Ybt QeoR.lean_rate root x body n ->YcM QeoR.lean_rate root x(Ybh((f,n)::l)).
Proof. intros D R P;refine(Ywp QeoR.lean_rate root x l f n R _);intros ps0 b rt0 L;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Theorem YmsK d l:Ybt QeoR.lean_rate root x(Yh guestFn_set_delegation)d ->rows_of d=Some l ->YcM QeoR.lean_rate root x(Ybh l).
Proof.
intros D Q;unfold rows_of in Q.
destruct(row_table _ _ _ _)as[l0|]eqn:Q0;[|discriminate Q].
destruct(Ymrx _ _ _)as[m|]eqn:Q1;[|discriminate Q].
destruct(YmsI _)as[c|]eqn:Q2;[|discriminate Q].
destruct(Ymjq _ _ call_body)as[q|]eqn:Q3;[|discriminate Q];injection Q as<-.
pose proof(YBK root x YmsE G)as E.
assert(R0:YcM QeoR.lean_rate root x(Ybh l0)).
{ refine(Ykrg QeoR.lean_rate root x[]flat_env[strlit "depth0_prepare"]E(List.Forall_nil _) (YmsG d)l0 _ Q0).
refine(put_row _ _ _ _ restore_port(put_row _ _ _ _ port_decl(put_row _ _ _ _ run_decl(put_row _ _ _ _ Yfud(QdPb.YktH _ _ _)D)Frames) (QeoR.direct_exp root x))Restore). }
assert(R1:YcM QeoR.lean_rate root x(Ybh((strlit "process_message",m)::l0))).
{ refine(put_row l0(strlit "process_message")Ycq m _ R0 _);[vm_compute;reflexivity|].
refine(Ymry QeoR.lean_rate YmsE l0 done_charge m root start0 x Top Once _ G R0 Q1).
intros y Ry;exact(Done y(reached_trans _ _ _ _ _ _ Top Ry)). }
assert(R2:YcM QeoR.lean_rate root x(Ybh((strlit "process_create_message",c)::(strlit "process_message",m)::l0))).
{ refine(put_row _(strlit "process_create_message")creation_body c _ R1(YmsJ _ _ R1 Q2));vm_compute;reflexivity. }
refine(put_row _(strlit "process_message_call")call_body q _ R2(Ymk0 QeoR.lean_rate root x _ _ _ _ E R2 Q3));vm_compute;reflexivity.
Qed.
End Rows.
  Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YmsL:Yyx QeoR.lean_rate(Yh guestFn_state_restore)Qeu5.reef_fee.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(Qeu5.reef_restore _ _ k D M).
Qed.
Definition YmsM C:=Yyx C(Yh guestFn_run_frames)frames_total.
Definition YmsN C:=covered_starts(fun _ _ s0 k=>QeuI.done_rounds C(set_clock k s0)done_charge).
Theorem system_rows C:C<=QeoR.lean_rate ->YmsM C ->YmsN C ->YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(YaW QG.entry_call start)Ysn/\ forall sys,reached QG.entry_call start system_body sys ->forall d l,Ybt QeoR.lean_rate system_body sys(Yh guestFn_set_delegation)d ->rows_of d=Some l ->YcM QeoR.lean_rate system_body sys(Ybh l)).
Proof.
intros Le Frames Finish A Bl.
assert(R:YmsM QeoR.lean_rate).
{ refine(Ya8 _ _ _ Frames);intros input ctxt s0 k H s Re M Hp.
refine(YGH C QeoR.lean_rate s _ _ Le _ M Hp(H s Re M Hp));vm_compute;reflexivity. }
assert(Fin:YmsN QeoR.lean_rate).
{ refine(Ya8 _ _ _ Finish);intros input ctxt s0 k H s Re Dw M Hp.
refine(YGH C QeoR.lean_rate s _ _ Le _ M Hp(H s Re Dw M Hp));vm_compute;reflexivity. }
refine(Ya8 _ _ _(Yab _ _(Ykrx A Bl)(Yab _ _ R(Yab _ _(Yab _ _ Ymre(Yab _ _ Fin Ymja)) (Yab _ _(Yab _ _ QdXh.state_restore_covered YmsL)QeuL.Ymrz))))).
intros input ctxt s0 k(G&Hr& (Once&Done&Tail) & (Undo&Reef) &Cheap);cbv zeta;pose proof(Ykrr _ _ G)as L;split;[exact L|].
intros sys Rx d l Hd Q.
refine(YmsK system_body(set_clock k s0)sys Rx Once Done _(QhT.YlS _ _ _ _ _ _ _ Rx Hr) (QhT.YlS _ _ _ _ _ _ _ Rx Reef) (fun u Ru=>Tail u(reached_trans _ _ _ _ _ _ Rx Ru))d l Hd Q).
apply List.Forall_cons;[refine(QdPb.put_given _ _ _ _ _ _(QdPb.YktA _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply QdqU.Ylcc;[exact(Cheap sys Rx)|].
refine(List.Forall_impl _ _ L);intros a;exact(QdPb.YktB _ _ _ _ Rx a).
Qed.
Theorem YmsO C l:C<=QeoR.lean_rate ->YmsM C ->YmsN C ->YjL YFC YE1 ->YK2 ->rows_of 0=Some l ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in List.Forall(YaW QG.entry_call start)Ysn/\ forall sys,reached QG.entry_call start system_body sys ->YcM QeoR.lean_rate system_body sys(Ybh l)).
Proof.
intros Le Frames Finish A Bl Q.
refine(Ya8 _ _ _(Yab _ _(system_rows C Le Frames Finish A Bl)QeuQ.YmsD)).
intros input ctxt s0 k((L&All) &Free);cbv zeta;split;[exact L|].
intros sys Rx;refine(All sys Rx 0 _ _ Q).
intros en At;exfalso;exact(Free sys en Rx At).
Qed.
End AtCost.
End QeuR.
Module QeuS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QeN QNZ Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QeN QNZ Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import Qac Qet Qff Qad.
Import QdWy QrC.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma sys_follows:follows_scan sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sys_floor:floor_ok sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sys_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s Ybf z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YoG;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yl9h _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YdS _ _ _ _(proj2(proj2(proj2 Yl9g))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
Theorem sys_builder_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YhQ z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YhQ=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YoG;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yl9h _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YdS _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
  Lemma system_exchange {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok sys_body=true -> (forall d,(forall z,reached sys_body(Ycw 1 s)Ybf z ->room s<=room z+d) -> (forall z,reached sys_body(Ycw 1 s)YhQ z ->room s<=room z+d) ->YdR rate s sys_body(price+byte*d)) ->YdR(rate+byte)s sys_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YdS _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached sys_body(Ycw 1 s)Ybf z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_suffix(Ycw 1 s)z(Ycw 1 t)r M R(YHf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached sys_body(Ycw 1 s)YhQ z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_builder_suffix(Ycw 1 s)z(Ycw 1 t)r M R(YHf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QeuS.
Module QeuT.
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
Import Qat Qa9 QaQ QaM Qcv QJ Qab QvP Qh5 QyK.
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
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QFF QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 Qcs3 QPI QuY QSB Qcsy Qcss QvG QHx QzJ QkV.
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
Import QN QaM QqO QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QkV QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QTi QTO QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import Q6K Q1J QKn Qc3y QkV QUh QyK Q5d QcvR QTi.
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv QdDl Qd9S QdDm QTO QdOp QdPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg QdPO Qfl QdPV QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu QdWx.
Import QT QN QJ Qcv QeN Qab Q3l QdPw Qcg.
Import QeuS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:N:=Eval vm_compute in match row_price[] (fun _=>None) []short_exit with Some n=>n|None=>0 end.
Definition merge_exit:prog 64:=Seq YbgB short_exit.
Definition YmsP(merge:N):N:=1+(YA YbgB+(merge+0)+exit_fee).
Definition YmsQ(base merge:N):N:=1+(YA Ybb+(base+0)+YmsP merge).
Lemma YmsR:row_price[] (fun _=>None) []short_exit=Some exit_fee.
Proof. vm_compute;reflexivity. Qed.
Lemma nothing_known {F} root(x:state 64 F):Yhi root x(fun _=>None).
Proof. intros f ps body rt m _ H;discriminate H. Qed.
  End QeuT.
Module QeuU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QeN QNZ Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav QeN QNZ Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import Qac Qet Qff Qad.
Import QdWy QrC.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma sys_follows:follows_scan sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sys_floor:floor_ok sys_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sys_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s Ybf z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YoG;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yl9h _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YdS _ _ _ _(proj2(proj2(proj2 Yl9g))) (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
Theorem sys_builder_suffix {F} (s z t:state 64 F)r:mapped s ->reached sys_body s YhQ z ->evaluate(sys_body,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YhQ=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YoG;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached sys_body s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(sys_follows)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yl9h _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YdS _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
  Lemma system_exchange {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok sys_body=true -> (forall d,(forall z,reached sys_body(Ycw 2 s)Ybf z ->room s<=room z+d) -> (forall z,reached sys_body(Ycw 2 s)YhQ z ->room s<=room z+d) ->YdR rate s sys_body(price+byte*d)) ->YdR(rate+byte)s sys_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YdS _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached sys_body(Ycw 2 s)Ybf z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_suffix(Ycw 2 s)z(Ycw 2 t)r M R(YHf 2 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached sys_body(Ycw 2 s)YhQ z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(sys_builder_suffix(Ycw 2 s)z(Ycw 2 t)r M R(YHf 2 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End QeuU.
Module QeuV.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5 QyK.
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
Import Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 Qti QmH QEL QRP QFF Qcrt QEQ QW3 Qcrr QDX QGs QQk Qcs4 Qcs3 QSB Qcsy Qcss QvG QHx QzJ.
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
Import QN QaM QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QcvP QcvQ QAk QEQ QVg Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import QyK.
Import Qby QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcn QdDl Qd9S QdDm QdPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg Qff QdPO Qfl QdPV QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu QdWx QCZ.
Import QT QN QJ QeN Qab Q3l QdPw Qcg.
Import Qff QeuS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QeuT.
  Lemma YmsS {F} C D root(start:state 64 F)p n:C<=D ->floor_ok p=true ->Ybt C root start p n ->Ybt D root start p n.
Proof. intros Le Ok R s At M H;exact(YGH C D s p n Le Ok M H(R s At M H)). Qed.
Lemma YmsT C D p n:C<=D ->floor_ok p=true ->Yyx C p n ->Yyx D p n.
Proof.
intros L Fl P;refine(Ya8 _ _ _ P);intros input ctxt s0 k Q;exact(YmsS C D _ _ p n L Fl Q).
Qed.
End QeuV.
Module QeuW.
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
Import Qat Qa9 QaQ QaM Qcv QJ Qab QQ QvP Qh5 QyK.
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
Import Qhv Qsj QQu QA2 QH1 QmO QpH QlT QqH Qq2 Qyj Qq5 QC6 Qti QmH QEL QRP QGg QFF QfA Qcrt QEQ QW3 Qcrr QDX Qyp QqO QGs QQk Qcs4 Qcs3 QPI QuY QSB Qcsy Qcss QvG QHx QzJ QkV.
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
Import QG QN QQ QaM QqO QcJ QJ Qab QyK Qct6 QFH QX8 Q8W Qq2 QuY QcvP QcvQ QAk QEQ QPI QVg Qhv Qsj QfA QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QkV QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QTi QTO QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y QdDl QeW QdDm Qso.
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
Import Q6K Q1J QKn Qc3y QkV QUh QyK Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv Qcl Qcn QrC QdDl Qd9S QdDm QTO QdOp QdPa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg Qff QdOx QdPO QjS Qfl QdLF QdPV QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu QdWx.
Import QT QN QQ QJ QG Qcv QeN Qab Q3l QdPw Qcz Qcg.
Import Qff QrC Qki QNZ QeuU.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QeuT QeuV.
  Theorem YmsU C base byte mb merge(L:list(mlstring*N))rows plain n(x:S):List.Forall(YaW sys_body x)L ->YcM C sys_body x(Ybh rows) -> (forall p m,plain p=Some m ->Ybt C sys_body x p m) -> (forall d,(forall z,reached sys_body(Ycw 2 x)Ybf z ->room x<=room z+d) ->YbZ sys_body x merge_program(merge+mb*d)) -> (forall d,(forall z,reached sys_body x YhQ z ->room x<=room z+d) ->(forall z,reached sys_body x Ybf z ->room x<=room z+d) ->Ybt C sys_body x YcTh(base+byte*d)) ->surcharge(YmsQ 0 merge)plain(Yjj L) (Ybh rows)sys_body=Some n ->mapped x ->has_heap x ->YdR(C+(byte+mb))x sys_body(n+base).
Proof.
intros Gl Paid Plain Merge Builder Quote Mx Hx.
refine(system_exchange C(n+base) (byte+mb)x Mx Hx sys_floor _).
intros d Outer Program.
assert(Bd:Ybt C sys_body x YcTh(base+byte*d)).
{ apply Builder.
- intros z Rz;exact(Program(Ycw 2 z)(Yg3 2 _ _ _ _ Rz)).
- intros z Rz;exact(Outer(Ycw 2 z)(Yg3 2 _ _ _ _ Rz)). }
pose proof(YBK sys_body x L Gl)as E.
assert(Body:Ybt C sys_body x(Yh guestFn_incorporate_tx_into_block) (YmsQ 0 merge+(base+(byte+mb)*d))).
{ rewrite incorporation_body_exact.
assert(Ret:Ybt C sys_body x short_exit exit_fee).
{ exact(Ykrf C sys_body x[] (fun _=>None) []short_exit exit_fee(nothing_known _ _) (List.Forall_nil _) (YktH _ _ _)YmsR). }
assert(Exit:Ybt C sys_body x merge_exit(YmsP(merge+mb*d))).
{ eapply Y1S;[refine(paid_seq _ _ _ YbgB short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge+mb*d)0).
+intros ps body rt H;pose proof Ykt7 as D;rewrite H in D;injection D as ->.
exact(Yri C sys_body x merge_program(merge+mb*d)ltac:(vm_compute;reflexivity) (Merge d Outer)).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold YmsP,YbgB;lia. }
eapply Y1S;[refine(paid_seq _ _ _ Ybb merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(base+byte*d)0).
+intros ps body rt H;pose proof Ykt8 as D;rewrite H in D;injection D as ->;exact Bd.
+vm_compute;reflexivity.
+intros;discriminate.
- unfold YmsQ,YmsP,Ybb;rewrite N.mul_add_distr_r;lia. }
rewrite<-N.add_assoc.
exact(surcharge_ok(YmsQ 0 merge)plain _ _ _ _ _ _ Plain E Paid Body sys_body n Quote x(reached_root _ _)Mx Hx).
Qed.
Theorem YmsV C D base byte mb merge L rows plain n:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->List.Forall(YaW sys_body sys)L/\YcM C sys_body sys(Ybh rows) /\(forall p m,plain p=Some m ->Ybt C sys_body sys p m) /\(forall d,(forall z,reached sys_body(Ycw 2 sys)Ybf z ->room sys<=room z+d) ->YbZ sys_body sys merge_program(merge+mb*d))) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YhQ z ->room sys<=room z+d) ->(forall z,reached sys_body sys Ybf z ->room sys<=room z+d) ->Ybt C sys_body sys YcTh(base+byte*d)) ->C+(byte+mb)<=D ->surcharge(YmsQ 0 merge)plain(Yjj L) (Ybh rows)sys_body=Some n ->Yyx D sys_body(n+base).
Proof.
intros Tables Builder Le Quote.
refine(YmsT(C+(byte+mb))D sys_body(n+base)Le sys_floor _).
refine(Ya8 _ _ _(Yab _ _ Tables Builder)).
intros input ctxt s0 k(T&B)sys Root Ms Hs.
destruct(T sys Root)as(Gl&Paid&Plain&Merge).
exact(YmsU C base byte mb merge L rows plain n sys Gl Paid Plain Merge(B sys Root)Quote Ms Hs).
Qed.
End QeuW.
Module QeuX.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qfl QhS Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Q8E.
Import QdWs IRPreSettled.
Import words alignment.
Import Qao QT.
Import option.
Import QN QT.
Import Qao FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qfl Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgT QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QJ Qem Qgc QeN Qcl Qfl QhS Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT Qao QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS Q8E QdPw.
Import Qcl Qfl QhS IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcl QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdyi.
Import Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QPV.
Open Scope N_scope.
Import Qdyx Qdyy Qeod Qeoe Qeol Qeos Qeoj.
Import Qdyx Qeok Qeoj Qeoi QeoY QdvL.
Open Scope N_scope.
Import Qeox.
  Local Abbreviation least_rate:=Qdlx.least_rate.
Local Abbreviation low_price:=QeoZ.low_price.
Definition YmsW terminal:N:=terminal+row_fixed+(YA YJy+Y6x)*1747626+Y6x*1966078+tail_cost 0 0 0+(YA outer_loop+row_fixed)*1966078.
Definition system_from terminal:N:=low_price 0 0+YmsW terminal+YmkF.
Eval vm_compute in(system_from economical_price).
Eval vm_compute in Y6x.
Lemma YmsX e L:e<=19*L+300000 ->L<=6291456 ->e<=Y6x.
Proof. intros;change Y6x with(19*6291456+300000);lia. Qed.
Local Opaque QeoZ.low_price YmsW YmkF YmkG Y6x Ymkb system_from YmkI.
Section Systems.
Context(C low extra terminal flat:N)(short:N ->N).
Hypothesis Least:least_rate<=C.
Hypothesis Rates:low+extra<=C.
Hypothesis Flat_top:flat<=Y6x.
Hypothesis Short_top:forall L,short L<=19*L+300000.
Hypothesis Any_round:covered_starts(fun _ _ s0 k=>Ybt low QG.entry_call(set_clock k s0)Yg6 terminal).
Hypothesis Flat_round:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys Ybf z ->settled Ybf z low extra Yg6 flat).
Hypothesis Short_round:forall L,covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys Ybf z -> (forall q y,List.In q YtO ->reached Ybf z q y ->Qeoo.compact_entry L y) ->settled Ybf z low extra Yg6(short L)).
End Systems.
End QeuX.
Module QeuY.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS QdTj Qcz Q8E.
Import IRPreSettled Qdgg.
Import words alignment.
Import QU QQ.
Import Qao QT.
Import option.
Import QN QT.
Import QQ Qao FrameIterationWork QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgT QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao QQ Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS Q8E QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK IRPreSettled Qdgg.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QaL QPV.
Open Scope N_scope.
Import Qdyx Qdyy Qeod Qeoe Qeol Qeos Qeoj Qdgg.
Import Qdyx Qeok Qeoj QeoY QdvL.
Open Scope N_scope.
Import Qeox.
Import Qdyz QeuX.
    Definition list_slope:N:=102689282126.
Lemma square_bound(x y:N):4*(x*y)<=(x+y)*(x+y).
Proof.
destruct(N.le_ge_cases x y)as[L|L];[replace y with(x+(y-x))by lia;generalize(y-x)|replace x with(y+(x-y))by lia;generalize(x-y)];intro d;ring_simplify;nia.
Qed.
Lemma list_trade s e:40*e+19*s<=19*251658240+16000000 ->s*e<=73728*list_slope.
Proof.
intro H.
pose proof(square_bound(40*e) (19*s))as B.
pose proof(N.mul_le_mono _ _ _ _ H H)as T.
replace(4*(40*e*(19*s)))with(3040*(s*e))in B by ring.
unfold list_slope;lia.
Qed.
Lemma list_product m c d L e:128*m+144*c<=d ->128*m+144*c+40*L<=251658240 ->e<=19*L+400000 ->e*(m*c)<=list_slope*d.
Proof.
intros D Heap Cost.
set(s:=128*m+144*c)in*.
pose proof(list_trade s e ltac:(lia))as Price.
pose proof(square_bound(128*m)(144*c))as P.
replace(4*(128*m*(144*c)))with(73728*(m*c))in P by ring.
apply(N.mul_le_mono_pos_l _ _ 73728 ltac:(lia)).
rewrite(N.mul_comm e),N.mul_assoc.
eapply N.le_trans;[apply N.mul_le_mono_r;exact P|].
change(s*s*e<=73728*(list_slope*d)).
rewrite<-N.mul_assoc,(N.mul_comm s(s*e)),N.mul_assoc.
exact(N.mul_le_mono _ _ _ _ Price D).
Qed.
  Definition list_unit:N:=Eval vm_compute in(YA outer_loop+row_fixed+Y6x)/128+1.
Definition list_inner:N:=Eval vm_compute in(YA YJy+Y6x)/144+1.
Definition YmsY terminal:N:=terminal+row_fixed+tail_cost 0 0 0.
Definition YmsZ:N:=Eval vm_compute in list_unit+list_inner+list_slope.
Print YmsZ.
Lemma affine_parts m c d a b i j:128*m+144*c<=d ->a<=i*128 ->b<=j*144 ->a*m+b*c<=(i+j)*d.
Proof.
intros D A B;rewrite N.mul_add_distr_r.
apply N.add_le_mono.
- eapply N.le_trans;[apply N.mul_le_mono_r;exact A|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
- eapply N.le_trans;[apply N.mul_le_mono_r;exact B|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
Qed.
Local Opaque Y6x list_unit list_inner list_slope.
Lemma tail_arith a b g h i j k l p q r:a<=b+g+h ->i<=j+k ->g+l+k<=p ->h<=q ->r+i+l+a<=r+j+b+(p+q).
Proof. lia. Qed.
Lemma tail_linear terminal e m c d:128*m+144*c<=d ->e<=Y6x -> (YA YJy+e)*(m*c)<=list_slope*d ->Ymkb terminal e m c<=YmsY terminal+YmsZ*d.
Proof.
intros D E P;unfold Ymkb;pose proof(Ymka e m c)as T.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:YA outer_loop+row_fixed+Y6x<=list_unit*128)by(vm_compute;discriminate).
assert(B:YA YJy+Y6x<=list_inner*144)by(vm_compute;discriminate).
pose proof(affine_parts m c d(YA outer_loop+row_fixed+e) (YA YJy+e)list_unit list_inner D ltac:(lia)ltac:(lia))as K.
unfold YmsY.
change YmsZ with(list_unit+list_inner+list_slope).
rewrite(N.mul_add_distr_r(list_unit+list_inner)).
rewrite(N.mul_add_distr_r _ e m)in K.
exact(tail_arith _ _ _ _ _ _ _ _ _ _ _ T Row K P).
Qed.
Lemma Ymsa(sys z:state 64 HostMemory.HostMemory)C d terminal flat(short:N ->N):flat<=Y6x ->(forall L,short L<=19*L+300000) ->mapped z ->has_heap z ->pair_at 0 sys z ->YmkQ z 0 0 ->room sys<=room z+d ->Ybt C Ybf z Yg6 terminal ->normal_paid C Ybf z Yg6 flat -> (forall L,(forall q y,List.In q YtO ->reached Ybf z q y ->Qeoo.compact_entry L y) ->normal_paid C Ybf z Yg6(short L)) ->YdR C z Ybf(YmsY terminal+YmsZ*d).
Proof.
intros Flat_top Short_top M H(tx&out&m&Ts&Slot&Cell&Few&Le&All) (tx1&sources&Cz& (out1&m1&D&Ts1&Slot1&Cell1&Le1&Top&Peak&Counts) &Compact)B Term Normal Short.
rewrite Ts in Ts1;injection Ts1 as<-.
pose proof(proj2 Slot1)as O;rewrite(proj2 Slot)in O;injection O as<-.
pose proof(proj2 Cell1)as Read;rewrite(proj2 Cell)in Read;injection Read as<-.
set(c:=N.min D((d-128*w2n m)/144)).
assert(Cbound:128*w2n m+144*c<=d).
{ pose proof(N.Div0.mul_div_le(d-128*w2n m)144);unfold c;lia. }
assert(Actual:forall st,reached Ybf z YgN st ->0<=clock st ->exists ptr a,Ya st(strlit "inner")ptr/\Yan st ptr 24 a/\w2n a<=c).
{ intros st R L.
destruct(All st R L)as(ptr&a&P&Sd&_&S).
destruct(Counts st R L)as(ptr1&a1&P1&Sd1&N1).
unfold Ya in P,P1;rewrite P in P1;injection P1 as<-.
pose proof(proj2 Sd1)as T;rewrite(proj2 Sd)in T;injection T as<-.
exists ptr,a;split;[exact P|split;[exact Sd|]].
apply N.min_glb;[exact N1|apply N.div_le_lower_bound;lia]. }
destruct(N.eq_dec D 0)as[Zero|Pos].
- refine(YWJ C z _ _ _(Ymkc C terminal z flat tx out m c M H Ts Slot Cell Actual Term Normal)_).
apply tail_linear;[exact Cbound|exact Flat_top|].
assert(c=0)as ->by(unfold c;lia);rewrite !N.mul_0_r;apply N.le_0_l.
- set(L:=YmkI 0(w2n m)D).
specialize(Short L(fun q y I R=>Compact _ _ _ _ Cz(proj2 Slot)(proj2 Cell)Peak Pos q y I R(N.le_0_l _))).
refine(YWJ C z _ _ _(Ymkc C terminal z(short L)tx out m c M H Ts Slot Cell Actual Term Short)_).
apply tail_linear;[exact Cbound|exact(YmsX _ L(Short_top L)(list_top _ _ _))|].
refine(list_product _ _ _ L _ Cbound _ _).
+destruct(proj1 Peak)as[Zero|[Heap _]];[contradiction|].
unfold L,YmkI;rewrite(proj2(N.eqb_neq _ _)Pos).
pose proof(N.Div0.mul_div_le(251658240-128*0-128*w2n m-144*D)40);unfold c;lia.
+pose proof Ymke;pose proof(Short_top L);lia.
Qed.
End QeuY.
Module QeuZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QNZ Qgc QdPu QdPw QXS QdgT QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QNZ Qcg QdPt QXS QdTj Qcz QhT.
Import QdWs IRPreSettled.
Import words alignment.
Import Qao QT.
Import option.
Import QN QT.
Import Qao FrameIterationWork QY QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import QhT.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgT QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao Qdc QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ Qaf Qow QOD QaQ Qha Qef QhA Qkb QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh Qaf QJ QN Qat QG.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QJ QY Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT Qao QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QNZ Qcg QdPt QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qaf QdPy QdQ9 QCZ QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdyg Qdyi.
Import Qgc QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QaL QPV.
Open Scope N_scope.
Import Qdyx Qdyv Qdyy Qeod Qeoe Qeol Qeos Qeoj.
Import Qdyx Qeok Qeoj QeoY QdvL.
Open Scope N_scope.
Import Qeox.
Import Qdyz QeuX Qdqg QeuY.
  Local Abbreviation least_rate:=Qdlx.least_rate.
Local Abbreviation low_price:=QeoZ.low_price.
Definition Ymsb terminal:N:=low_price 0(YmsY terminal).
Definition Ymsc:N:=Eval vm_compute in YmsZ+(YA account_loop+QdvW.row_fee)/128+1.
Print Ymsc.
Eval vm_compute in(Ymsb economical_price).
Lemma Ymsd terminal m d:128*m<=d ->low_price m(YmsY terminal+YmsZ*d)<=Ymsb terminal+Ymsc*d.
Proof.
intro H.
assert(U:YA account_loop+QdvW.row_fee<=(Ymsc-YmsZ)*128)by(vm_compute;discriminate).
assert(V:YmsZ<=Ymsc)by(vm_compute;discriminate).
unfold Ymsb,QeoZ.low_price.
revert U V;generalize(YA account_loop+QdvW.row_fee)Ymsc YmsZ(YmsY terminal);intros r y z f U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*128*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Local Opaque QeoZ.low_price Ymsb Ymsc YmsY YmsZ Y6x Ymkb YmkI.
Section Systems.
Context(C low extra terminal flat:N)(short:N ->N).
Hypothesis Least:least_rate<=C.
Hypothesis Rates:low+extra<=C.
Hypothesis Flat_top:flat<=Y6x.
Hypothesis Short_top:forall L,short L<=19*L+300000.
Hypothesis Any_round:covered_starts(fun _ _ s0 k=>Ybt low QG.entry_call(set_clock k s0)Yg6 terminal).
Hypothesis Flat_round:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys Ybf z ->settled Ybf z low extra Yg6 flat).
Hypothesis Short_round:forall L,covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys Ybf z -> (forall q y,List.In q YtO ->reached Ybf z q y ->Qeoo.compact_entry L y) ->settled Ybf z low extra Yg6(short L)).
Theorem system_builder_share:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall d,(forall z,reached sys_body sys YhQ z ->room sys<=room z+d) ->(forall z,reached sys_body sys Ybf z ->room sys<=room z+d) ->Ybt C sys_body sys(Yh guestFn_update_builder_from_tx)(Ymsb terminal+Ymsc*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ Qeos.joint_system_tables(Yab _ _ QesS.system_pair_tables(Yab _ _ Any_round(Yab _ _ Flat_round(Yab _ _(QesO.Ympt Ycn Yei)(Ymkg _ Short_round)))))))).
intros input ctxt s0 k(Facts&Tables&Pairs&Rate&Normal&Known&ShortRow)sys Root d Acc Bound s At Ms Hs.
change(reached sys_body sys YhQ s)in At;change(YdR C s YhQ(Ymsb terminal+Ymsc*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(proj2(Tables sys Root))as Outer;destruct(Pairs sys Root)as(Accounts&Pair).
destruct(Qeoe.system_builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs&Enter).
destruct(Accounts inc b Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YWJ C s _ _ _(QeoZ.low_counted C s(YmsY terminal+YmsZ*d)tx acc m Least Ms Hs(Known sys s Root At)Ts Slot Cell _)(Ymsd terminal(w2n m)d ltac:(lia))).
intros z Rz Mz Hz.
pose proof(reached_trans _ _ _ _ _ _ At Rz)as Az.
pose proof(reached_trans _ _ _ _ _ _ Root Az)as Rs.
destruct(Qeoe.Ymk6 b s z(proj1 Ms)Fs Enter Rz)as(fh&Visit&Entry&Loop&Tail).
assert(Cb:charged b 0).
{ destruct(proj1(Tables sys Root)inc b Seen Build Fb)as(_&tx2&acc2&c2&T2&S2&C2&_&Ch);destruct Ch as(tx3&acc3&c3&T3&S3&C3&_).
exists tx3,acc3,c3;split;[exact T3|split;[exact S3|split;[exact C3|apply N.le_0_l]]]. }
pose proof(Pair inc b fh z Seen Build Fb Visit Entry Loop Tail Az)as Two.
pose proof(Outer inc b fh z 0 Seen Build Fb Visit Entry Loop Tail Az Cb)as Lists.
assert(Low:low<=C)by(clear -Rates;lia).
assert(Term:Ybt C Ybf z Yg6 terminal).
{ intros x Rx Mx Hx;refine(YGH low C x _ _ Low scan_floor Mx Hx _).
exact(YlS _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx). }
refine(Ymsa sys z C d terminal flat short Flat_top Short_top Mz Hz Two Lists(Bound z Az)Term _ _).
- intros x r y w Rx Mx Hx E Nm W;exact(YlnB _ _ _ _ low extra C scan_floor Rates(Normal sys z Root Az)x r y w Rx Mx Hx E Nm W).
- intros L Ready x r y w Rx Mx Hx E Nm W;exact(YlnB _ _ _ _ low extra C scan_floor Rates(ShortRow L sys z Root Az Ready)x r y w Rx Mx Hx E Nm W).
Qed.
End Systems.
End QeuZ.
Module Qeua.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qcz QJ Qff.
Import QjS Qjq QeC FrameIterationWork Qa8.
Import Qhf Qoq Qcg.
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
Import Qbe QT Qap QN QQ Qam Qao Qay QZ Qa7 Qum QbM QcO Qab.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qcz QJ Qff.
Import QjS Qjq QeC FrameIterationWork Qa8.
Import Qhf Qoq Qcg QcO QsL Qfo Qtm QIm QH2 QDg QrL QIL QIH QrU QIM QIN QFL.
Open Scope N_scope.
Import QeaV QjX.
Local Opaque evaluate Yi guestAst source_work normal_quote_using YbL YaI Ybo walk known Yea.
Open Scope N_scope.
  Definition stop_guard:=match Yex with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition stop_arm:prog 64:=match Yex with If _ a _=>a|_=>panLang.Skip end.
Definition step_arm:prog 64:=match Yex with If _ _ b=>b|_=>panLang.Skip end.
Lemma step_shape:Yex=If stop_guard stop_arm step_arm/\stop_arm=Assign Local(strlit "done") (panLang.Const(n2w 1)) /\ stop_guard=panLang.Cmp NotEqual(Ybc(strlit "cur_cont")32) (panLang.Const(n2w 0)).
Proof. repeat split;reflexivity. Qed.
Lemma done_guard {F} (s:state 64 F)v:Yl3 s ->eval(YaZ s)stop_guard=Some v ->v=ValWord(n2w 1).
Proof.
intros(rec&Cur&Cell)V;rewrite(proj2(proj2 step_shape))in V.
assert(A:eval(YaZ s)(YfP(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply YdQ;exact Cur).
assert(Ld:forall w,eval(YaZ s)(Ybc(strlit "cur_cont")32)=Some w ->w=ValWord(n2w 1)).
{ intros w L;unfold Ybc in L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f]in L.
destruct(is_wf_shape _ _)in L;try discriminate L;destruct(classical_dec _)in L;try discriminate L.
injection L as<-;change(Val(Yl s rec 32)=ValWord(n2w 1));rewrite Cell;reflexivity. }
cbn[eval]in V;destruct(eval(YaZ s)(Ybc(strlit "cur_cont")32))as[w|]eqn:L;[|discriminate V].
rewrite(Ld w eq_refl)in V;injection V as<-;reflexivity.
Qed.
Lemma same_some {A} (a b:A):Some a=Some b ->a=b.
Proof. intro E;injection E;auto. Qed.
Lemma one_on:negb(bool_decide((n2w 1:word 64)=n2w 0))=true.
Proof. destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Z;[exfalso;apply bool_decide_spec in Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma select_steps:YA(If stop_guard stop_arm step_arm)+YA(Assign Local(strlit "done")(panLang.Const(n2w 1)))<=28.
Proof. vm_compute;discriminate. Qed.
Lemma set_room {F} (s:state 64 F)k v:room(set_var k v s)=room s/\(has_heap s ->has_heap(set_var k v s)).
Proof. split;[reflexivity|intro H;exact H]. Qed.
Lemma arm_paid {F} C(s:state 64 F):has_heap s ->YdR C s(Assign Local(strlit "done")(panLang.Const(n2w 1))) (YA(Assign Local(strlit "done")(panLang.Const(n2w 1)))).
Proof.
intros H r t k E Nt W;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
destruct(is_valid_value _ _ _)in E;injection E as<- <-.
- destruct(set_room s(strlit "done")(Val(panSem.Word(n2w 1))))as(R&K);split;[cbn[owed resumes];repeat match goal with|-context[room ?u]=>lazymatch u with s=>fail|_=>change(room u)with(room s)end end;lia|intros _;exact(K H)].
- split;[cbn[owed resumes];lia|discriminate].
Qed.
Lemma done_select {F} C(s:state 64 F):Yl3 s ->has_heap s ->YdR C(YaZ s)Yex 28.
Proof.
intros D H r t k E Nt W;destruct step_shape as(Sh&Arm&_);rewrite Sh in E,W;pose proof select_steps as Few.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval(YaZ s)stop_guard)as[v|]eqn:V.
- pose proof(done_guard s v D V)as Ev;subst v;cbn[ValWord]in E,W;rewrite one_on in E,W;cbn iota beta in E,W.
rewrite<-?YaO in W;rewrite Arm in E,W.
destruct(Yaz YA(Assign Local(strlit "done")(panLang.Const(n2w 1)))(YaZ s))as[j J];rewrite J in W.
rewrite Arm in Few;assert(Wk:YA(If stop_guard(Assign Local(strlit "done")(panLang.Const(n2w 1)))step_arm)+j=k)by exact(same_some _ _ W);clear W;subst k.
destruct(arm_paid C(YaZ s)(proj2(set_room s(strlit "done")(ValWord(n2w 0)))H)_ _ _ E Nt J)as(X&Y).
split;[lia|exact Y].
- injection E as<- <-;injection W as<-;split;[cbn[owed resumes];lia|discriminate].
Qed.
Definition done_round:N:=Eval vm_compute in 28+revert_exit_flat.
Definition done_exit:N:=Eval vm_compute in 2+(1+done_round).
Definition done_rounds {F} C(start:state 64 F)b:=forall s,reached QG.entry_call start YR s ->Yl3 s ->mapped s ->has_heap s ->YdR C s YR b.
Theorem done_dear:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->covered_starts(fun _ _ s0 k=>done_rounds lean_rate(set_clock k s0)done_exit).
Proof.
intros Sm Given;refine(Ya8 _ _ _(Yab _ _(Yab _ _ Given(Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Q9E.environment(Yab _ _ YQL undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At Dw M H.
specialize(G s At).
assert(Gm:List.Forall(YaW YR s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:QdzB.YoS Q9E.rate YR s(Qff.Ybh Q9E.rows)).
{ intros f ps body rt n D Q;exact(QdzB.hot_inside _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
pose proof(YDH _ _ _ Gm)as Env.
assert(GU:List.Forall(YaW YR s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YdK _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YaW YR s)new_given).
{ constructor;[|exact G].
refine(YdK _ _ "incorporate_child_on_success" YIw scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YaW YR s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YdK _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YaW YR s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YR s(Seq Yex Ybo) (YaZ s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Yex Ybo) (1+done_round)eq_refl _).
refine(YPI _ s 28 revert_exit_flat _(proj1 M)M H _ _ _ _).
- vm_compute;discriminate.
- vm_compute;discriminate.
- exact(done_select lean_rate s Dw H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YI _ _ _ _ L(M:mapped(YaZ s)))Hu).
Qed.
End Qeua.
Module Qeub.
Import QtP QlC QcP QZ Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import QcP.
Import Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Qag Qaf QY Qah QQ QZ QaT QDm QeF Qti QdO QXk QciA QtP QM1 Qcj6 QlC Qwm Qat Qac Qo3 Qcno QTs QR3 Qht QKs Qla QlT.
Import Q9B.
Import QcP Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ QXk Qag Qaf QY Qah QQ QZ Qwm QlC QaT QDm QeF QM1 Qti Qbb QUd QtP.
Import QtP QlC QcP QZ Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import QcP.
Import Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Qag Qaf QY Qah QQ QZ QaT QDm QeF Qti QdO QXk QciA QtP QM1 Qcj6 QlC Qwm Qat Qac Qo3 Qcno QTs QR3 Qht QKs Qla QlT.
Import Q9B.
Import QcP Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ QXk Qag Qaf QY Qah QQ QZ Qwm QlC QaT QDm QeF QM1 Qti Qbb QUd QtP.
Import Q9B.
Import QcP Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ QXk Qag Qaf QY Qah QQ QZ Qwm QlC QaT QDm QeF QM1 QtP Qla QKs QTs Qcnv.
Import QY9 Qc6C Qwm Qcnd Qcnf Qd0p Qcnz QdPR QdPS.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem system_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Yec en ->reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdM start sys bs arr ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->let Q:=Yn1 z0 h0 bs prior in Yh7 z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,YxA bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->YtT z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycf Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\Ydp en dir(Yij c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->Ye3 b bs arr/\Yb7 b tx/\ YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) -> (forall b q c len,Yj b=Yj en ->target_clear sys bs tx arr q ->YV q c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) ->QdX0.Yl9l b s tx/\exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys YaY en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YNr z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l)).
{ intros c l J;exact(YWH en b dir(Yij c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
destruct(YizF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words QClear ReadsAll(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece) (fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>YUJ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as(Finished0&_).
split.
{ clear -Fe Finished0.
destruct Finished0 as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yj s=Yj last)by exact(eq_trans Fe Eq).
exists mid,(Yo outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yl(Yj s)tx 32=panSem.Word(Yo outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yl(Yj s)(Yo outer)24=Yl mid(Yo outer)24);rewrite Fin.
exact(QdX0.count_kept mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
}
pose proof(YizK b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yej z0 en b bs tx Frame(Ych z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycf Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
exact(YksF start b final s z0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbH _ _ _ _ SysS)Dom0)(eq_trans(QUd.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))).
Qed.
End Qeub.
Module Qeuc.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN QG QAW QfA Qcv QbU QaT QDm QdO QciA QM1 Qcj6 Qat QlT.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN Qat QG QAW QfA Qcv QbU QaT QDm QM1.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QEc.
Import QlO.
Import QVt.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN QG QAW QfA Qcv QbU QaT QDm QdO QciA QM1 Qcj6 Qat QlT.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN Qat QG QAW QfA Qcv QbU QaT QDm QM1.
Import Q9B.
Import Qa9.
Import Qb9 Qas QeN QT QH9 Qai QJ Qab QGa QN Qat QG QAW QfA Qcv QbU QaT QDm QM1 Qcnv.
Import QY9 Qc6C Qaw Qd0p Qd0s Qcnz Qeub.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem scan_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq o ->reached Yaq o body sys ->reached body sys Yec inc ->YjXf start sys o inc inc packet bs pl rows n bo arr ->reached YaY inc Ybb b ->Yj b=Yj inc ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx,QdX0.Yl9l b s tx/\exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&z0&h0&previous&prior&oldOwn&oldTx&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41&F42&F43&F44&F45&F46&F47&F48&F49&F50&F51&F52&F53).
exists tx;refine(system_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx D(Yaa _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F50 F51 F52 F53).
Qed.
End Qeuc.
Module Qeud.
  Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QBZ.
Import QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m.
Import QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qo3 Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B.
Import Q0C Qa9.
Import Qtx QH0 QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa QQj Qu9 QBs QCc Qn9 Qlq QN Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 Qag Qaf QY Qah QQ Qbi QZ QaT Qbm QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qcnv Qcnw.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qd0o QUM Qd0p Qcnz QdQ6 QdJ8 Qaw.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem first_entry_seeded input ctxt s0 fuel sys out en b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Yec en ->reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->YdM start sys bs arr ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->let Q:=fun(_:word 64)(_:N)=>False in Qc40.YvI en bs -> (forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->Ye3 b bs arr/\Yb7 b tx/\ YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) ->QdX0.Yl9l b s tx/\exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros owns D start Base Root To Seen Build Frame Run Late Site Fe Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key InputOrder Sponge DirFloor Words Q OuterEmpty Builder.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys YaY en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(Builder b final Build Frame Run)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(ReadsAll:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YizF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P ltac:(lia)Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words(fun c l(J:Q c l)=>match J with end)ReadsAll(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end) (fun c l(J:Q c l)=>match J with end))as(Finished0&_).
split.
{ clear -Fe Finished0.
destruct Finished0 as(mid&last&rv&hp0&outer&sources&_&Seen&_& (Ts&Slot& (Ready&_) &_) &_&_&_&_&Eq&_&_&_&_&_&_&Keep).
assert(Fin:Yj s=Yj last)by exact(eq_trans Fe Eq).
exists mid,(Yo outer);split;[exact Seen|split;[exact Ts|split;[exact(proj2 Slot)|]]].
destruct Keep as(_&_&Tx&Wouter).
split.
- change(Yl(Yj s)tx 32=panSem.Word(Yo outer));rewrite Fin;exact(eq_trans Tx(proj2 Slot)).
- change(Yl(Yj s)(Yo outer)24=Yl mid(Yo outer)24);rewrite Fin.
exact(QdX0.count_kept mid last hp0 outer Ready(Wouter hp0 outer Ready(proj2 Slot))).
}
pose proof(YizK b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q Q(fun _ _ J=>J)Finished0)as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(proj1 Ord)as BsKey.
assert(EmptyB:Qc40.YvI b bs)by exact(Qc40.YhSE en b bs Frame OuterEmpty).
assert(OldRows:exists h0 old,List.Forall2(YaU b bs)(block_rows++[YaL])old/\forall r,List.In r old ->YaB b h0 r).
{ pose proof Input as(_&h0&_&_&_&old&fresh&_&_&_&BlO&_&_&StrongO&_).
exists h0,old;split;[exact BlO|intros r Ir;exact(StrongO r(List.in_or_app _ _ _(or_introl Ir))(or_introl Ir))]. }
destruct OldRows as(h0&old&RowsO&ReadyO).
exact(Ykvc start b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 old M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf Hi Fields FitPacket Size Finished Fe Rs RowsO ReadyO EmptyB).
Qed.
Theorem open_facts_seeded input ctxt s0 k lower sys o inc packet bs pl rows n bo arr b final s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq o ->reached Yaq o body sys ->reached body sys Yec inc ->Y8b start sys o inc packet bs pl rows n bo arr ->Qc40.YvI inc bs ->reached YaY inc Ybb b ->Yj b=Yj inc ->evaluate(Ybb,b)=(None,final) ->lower<=clock final ->reached YaY inc(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->exists tx,QdX0.Yl9l b s tx/\exists extra H Old,YXU s bs tx arr extra H Old.
Proof.
intros D start U P Root To Seen Facts Outer Build Frame Run Late Site Fe.
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(F0&F1&F2&F3&F4&F5&F6&F7&F8&F9&F10&F11&F12&F13&F14&F15&F16&F17&F18&F19&F20&F21&F22&F23&F24&F25&F26&F27&F28&F29&F30&F31&F32&F33&F34&F35&F36&F37&F38&F39&F40&F41).
exists tx;refine(first_entry_seeded input ctxt s0 k sys o inc b final s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v D(Yaa _ _ _ D)Root To Seen Build Frame Run Late Site Fe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 U P F17 F18 F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F36 F37 F38 F39 F40 Outer(fun b1 _ S1 E1 _=>F41 b1 S1 E1)).
Qed.
End Qeud.
Module Qeue.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai Qa9 QaQ Qcv Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM Qcnz QdLF QdPP QdPU.
Import QcJ Qhv Qai QbL Qcv Qaf.
Import QI9.OpusSystemCutLater.
Import QdPV QdQ1 QdJC QdQ3 Qeuc Qeud.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition Ymse(sys s:S)tx:Prop:=exists b,reached sys_body sys Ybb b/\ QdX0.Yl9l b s tx.
Theorem system_seeded_from input ctxt s0 k lower sys(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->reached QG.entry_call start sys_body sys ->reached sys_body sys merge_program s ->lower+1+1<=clock s ->exists bs tx arr extra H Old,YXU s bs tx arr extra H Old/\ Ymse sys s tx.
Proof.
intros D start U P Seeds Txs Root At Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YkvY sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&final&Seen&Build&Frame&Run&Site&Fe&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(Yas _ _ _ _ Build)as T3.
assert(Rb:reached sys_body sys Ybb b).
{ destruct sys_seed_tail as(q&Eq&_);rewrite Eq in Seen.
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Seen(seq_left_run _ _ _))Build). }
assert(Late:lower+1+1<=clock inc)by lia.
destruct(YjaV input ctxt s0 k(lower+1)inc D U P(reached_trans _ _ _ _ _ _ Root Seen)ltac:(lia))as[First|Later].
- destruct(Ykvb input ctxt s0 k lower inc D U P Seeds Late First)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts&Outer).
destruct(open_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Outer Build Frame Run ltac:(lia)Site Fe)as(tx&Link&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;split;[exact Seed|exists b;auto].
- destruct(Ykva input ctxt s0 k lower inc D U P Seeds Txs Late Later)as(sys1&out&packet&bs&pl&rows&n&bo&arr&Ro&To&Se&Facts).
destruct(scan_facts_seeded input ctxt s0 k(lower+1)sys1 out inc packet bs pl rows n bo arr b final s D U P Ro To Se Facts Build Frame Run ltac:(lia)Site Fe)as(tx&Link&extra&H&Old&Seed).
exists bs,tx,arr,extra,H,Old;split;[exact Seed|exists b;auto].
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem system_merge_seeded:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->exists bs tx arr extra H Old,YXU s bs tx arr extra H Old/\ Ymse(Ycw 2 sys) (Ycw 2 s)tx).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(system_seeded_from input ctxt s0(k+2)0(Ycw 2 sys) (Ycw 2 s)D U1 P1 Seeds Txs(Yg3 2 _ _ _ _ Root) (Yg3 2 _ _ _ _ At) (N.le_add_l _ _))as(bs&tx&arr&extra&H&Old&Seed&Link).
exists bs,tx,arr,extra,H,Old;split;[|exact Link];exact(YksM 2 s _ _ _ _ _ _ Seed).
Qed.
End Facts.
End Qeue.
Module Qeuf.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qem QbL Qcl Qcn Qfl QrC Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai Qa9 QaQ Qcv Qab QbU QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QN QJ QQ QbU Qai Qow QOD QaQ Qcy Qha Qef Qcv QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL Qcv QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS Qcv QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QrC QPV.
Open Scope N_scope.
Import Qdyx Qdyy Qeod Qeoe QesQ QesP Qeok Qeoo Qdyz Qdqg QesR.
  Lemma pair_clock {F}(c:N)(sys z:state 64 F):pair_at c(Ycw c sys)(Ycw c z) ->pair_at 0 sys z.
Proof.
intros(tx&out&m&Ts&Slot&Cell&Few&Le&All);exists tx,out,m;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Few|split;[exact Le|]]]]].
intros st At _;exact(All(Ycw c st)(Yg3 c _ _ _ _ At)(N.le_add_l c(clock st))).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_pair_at(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z,reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)fh ->Yj fh=Yj b ->evaluate(While outer_guard YbX,fh)=(None,z) ->reached Ybb b Ybf z ->reached sys_body sys Ybf z ->lower+1+1<=clock z ->pair_at(lower+1+1)sys z.
Proof.
intros Root0 inc b fh z1 Route Build Frame Visit Entry Loop Tail At Time.
pose proof(Yaa _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(Ympx input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route ltac:(lia))as(out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(QesQ.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&_&High&_&_&Dir& (owns&Tabs&Cover) &_&All).
refine(YlnQ start sys z1 bs tx msg fence first owns h0 outer sources(lower+1+1)M(reached_trans _ _ _ _ _ _ Root0 At)Limit Floor Tabs Cover High Dir _).
intros st R L;exact(All st R ltac:(lia)).
Qed.
Theorem system_taken_at sys inc(b:S):reached QG.entry_call start sys_body sys ->reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_taken sys b.
Proof.
intros Root0 Route Build Frame Time.
destruct(Ympx input ctxt s0 k lower sys inc D U P Seeds Txs Root0 Route Time)as(out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&_&_&_&_&_&_&_&_&Builder).
destruct(Builder b Build Frame)as(_&Fields&initialX&_&_&_&_&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Fields(proj1 Input)).
Qed.
End At.
Theorem system_pair_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_taken sys b) /\ (forall inc b fh z,reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)fh ->Yj fh=Yj b ->evaluate(While outer_guard YbX,fh)=(None,z) ->reached Ybb b Ybf z ->reached sys_body sys Ybf z ->pair_at 0 sys z)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(taken_clock 2 sys b(system_taken_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 inc)(Ycw 2 b) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z Route Build Frame Visit Entry Loop Tail At.
refine(pair_clock 2 sys z(system_pair_at input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys) (Yg3 2 _ _ _ _ Root)(Ycw 2 inc)(Ycw 2 b)(Ycw 2 fh)(Ycw 2 z) (Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(Yg3 2 _ _ _ _ Visit)Entry _(Yg3 2 _ _ _ _ Tail)(Yg3 2 _ _ _ _ At) (N.le_add_l _ _))).
exact(YHf 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End Qeuf.
Module Qeug.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qay Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK Qaf QZ QaM QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdLF QdPP QdPU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y5O.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdX1 QdX0 QdTj QdTk QdPV Qcz QZ QeN.
Import finite_map.
Import mlstring.
Definition outer_receipt(sys s:S)tx:Prop:=exists z tab,reached Yae sys Ybf z/\ FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yl z tx 32=panSem.Word tab/\Yl s tx 32=panSem.Word tab/\ Yl s tab 24=Yl z tab 24.
Import QdX2 QdX3.
Import words.
Import QdXo Qdz9.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdz8.
Local Opaque Qdz1.reserved.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem Ymsf:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->forall d,(forall z,reached sys_body(Ycw 2 sys)Ybf z ->room sys<=room z+d) ->QbT.Ybq s merge_program(merge_base+merge_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Qeue.system_merge_seeded Ycn Yei) (Yi9 2 _ Qeuf.system_pair_tables)))).
intros input ctxt s0 k(Facts&Link&Delta)sys s Root At d Bound.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Link sys s Root At)as(bs&tx&arr&extra&H&Old& (hp&old&others&Src&bw&ow&T&Seed&_) &b&Rb&z&tab&Visit&Tz&Oz&Os&Same).
pose proof(reached_trans _ _ _ _ _ _ Rb Visit)as Rz.
pose proof(Yg3 2 _ _ _ _ Root)as Raised.
assert(Code:code(Ycw 2 sys)=Yi)by exact(YN _ _(proj1 M)_ _ Root).
destruct(QdQ9.Ykve _ _ Code Rz)as(inc&b0&fh&endz&Seen&Build&Frame&Visit0&Entry&Loop&Tail& <-).
destruct(proj2(Delta(Ycw 2 sys)Raised)inc b0 fh z Seen Build Frame Visit0 Entry Loop Tail Rz)as(tx0&tab0&m&G& (_&O) & (_&Count) &_&Budget&_).
change(Yl s tx 32=panSem.Word tab)in Os.
change(Yl s tab 24=Yl z tab 24)in Same.
rewrite Tz in G;injection G as<-;rewrite Oz in O;injection O as<-.
pose proof(proj1(proj2 Seed))as Co;rewrite Os in Co;injection Co as<-.
change(room z+160+128*w2n m<=room sys)in Budget.
pose proof(Bound z Rz)as D.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Qdz6.merge_union_credits _ s hp _ bs tx arr old others Src bw tab M Site T Seed)as U.
pose proof(Yl9p _ s hp _ bs tx arr old others Src bw tab m M Site T Seed(eq_trans Same Count))as Outer.
pose proof(Ylnu _ s _ bs tx arr others Src bw tab m M Site U Outer(conj(ex_intro _ hp(ex_intro _ old(conj T Seed)))(eq_trans Same Count)))as Paid.
intros r t j E Good W;refine(N.le_trans _ _ _(Qdz1.YlnW _ _ _ _ _ Paid r t j E Good W)_).
apply merge_affine;[lia|].
pose proof T as(H0&_&Hi&_).
assert(Hs:Qcg.has_heap s)by(exists 0,hp;split;[exact H0|split;[apply N.le_0_l|exact Hi]]).
destruct Hs as(low&Fl);pose proof(Qcg.YkUq low s Fl);lia.
Qed.
End Facts.
End Qeug.
Module Qeuh.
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
Import Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import Qsj QlT Qyj QGg QFF QSB QvG.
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
Import QG QN QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QG QN QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qej.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy QFv Qcg Qff QdOx QdPO Qjq QjS Qfl QbY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdPb.
  Import QdPc QdQA QdjX QdXg QdXq.
  Import QT QN QJ QG Qki QeN QNZ Qab Q3l QdPw Qcz Qcg.
Import Qff QdWx QeuT QeuW QeuZ.
  Import Qsp QrL.
  Definition Ymsg:=Qeua.done_exit.
Definition Ymsh n:=QeuR.rows_of n Ymsg 0.
Section AtPrice.
Variable frames:N.
Variable table:list(mlstring*N).
Hypothesis rows_ok:Ymsh frames=Some table.
Hypothesis runs:YjL YFC YE1 ->YK2 ->Yyx 485000000000(Yh guestFn_run_frames)frames.
Definition system_list:list(mlstring*N):=((strlit "merge_tx_into_block",YlAW)::Ysn).
Definition Ymsi:=row_price[] (Yjj system_list)table.
Definition Ymsj:=surcharge(YmsQ 0 Qdz9.merge_base)Ymsi(Yjj system_list) (Ybh table)Yww.
  Variable share_zero:N.
Hypothesis share_computed:YZ6 Ymsj share_zero=true.
Definition Ymsk base slope:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yww sys ->forall d,(forall z,reached Yww sys QNZ.YhQ z ->room sys<=room z+d) ->(forall z,reached Yww sys Ybf z ->room sys<=room z+d) ->Ybt QeoR.lean_rate Yww sys YcTh(base+slope*d)).
Section Shared.
Local Opaque Yjj Ysn row_table row_price.
  Theorem Ymsl base slope D:YjL YFC YE1 ->YK2 ->YlAZ ->Ymsk base slope ->QeoR.lean_rate+(slope+Qdz9.merge_byte)<=D ->Yyx D Yww(share_zero+base).
Proof.
intros G Bl M B Le.
refine(YmsV QeoR.lean_rate D base slope Qdz9.merge_byte Qdz9.merge_base system_list table Ymsi share_zero _ B Le(some_value _ _ share_computed)).
pose proof(YkhR(Ykgz FrameIterationWork.YR _ _ G)Bl)as Gr.
pose proof(QeuR.YmsO frames Ymsg 485000000000 table ltac:(vm_compute;discriminate) (runs G Bl) (Qeua.done_dear QsT.YwR Gr)G Bl rows_ok)as Lists.
refine(Ya8 _ _ _(Yab _ _ Lists(Yab _ _ M(Qeug.Ymsf QcR.Ycn Qej.Yei)))).
intros input ctxt s0 k((L&Rows) &Merge&Actual)x Rx.
assert(Gl:List.Forall(YaW Yww x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt7(Merge x Rx))|].
refine(List.Forall_impl _ _ L);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(Rows x Rx)as Paid.
split;[exact Gl|split;[exact Paid|split]].
2:{ intros d Bound s r t j At _ E Good W;exact(Actual x s Rx At d Bound r t j E Good W). }
intros p m Q;exact(Ykrf QeoR.lean_rate Yww x[] (Yjj system_list)table p m(YBK Yww x system_list Gl) (List.Forall_nil _)Paid Q).
Qed.
End Shared.
  Definition builder_base:N:=Eval vm_compute in QesZ.low_builder.
Definition Ymsm:N:=Eval vm_compute in QesZ.low_both.
Definition precise_builder:Prop:=Ymsk builder_base Ymsm.
Theorem precise_builder_ok:precise_builder.
Proof. refine(QesZ.system_builder_share QeoR.lean_rate _);vm_compute;discriminate. Qed.
Definition system_flat:=share_zero+builder_base.
Theorem system_paid rate:511000000000<=rate ->YjL YFC YE1 ->YK2 ->YlAZ ->Yyx rate Yww system_flat.
Proof.
intros Le G Bl M.
refine(Ymsl builder_base Ymsm rate G Bl M precise_builder_ok _).
refine(N.le_trans _ 511000000000 _ _ Le).
vm_compute;discriminate.
Qed.
End AtPrice.
End Qeuh.
Module Qeui.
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
Import QN QT QQ QaQ QJ QG QaT Qlc QbY Qcc Qar QaF1 QiF Qao Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdJa Qdqn QiZ Qdqo Qdqp Qcg Qesb Qesa Qesc.
Definition Ymsn {F} root(start:state 64 F):=forall p s,Qer3.hot p=true ->reached root start p s ->YZ s.
Lemma Ymso {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ymsn QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct Qer3.hot_tables as(A1&A2&A3&A4).
refine(Yld Qer3.hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Definition Ymsp k sh f args(q:prog 64):option N:=match args with| []=>if bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")then Some 200 else if bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")then Some 176 else Ymq7 k sh f args q|_=>Ymq7 k sh f args q end.
Lemma Ymsq {F} C root(start:state 64 F)k sh f args q a b d:Ymsn root start ->Ymsp k sh f args q=Some d -> (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->YbZ root start body a) ->floor_ok(DecCall k sh f args panLang.Skip)=true ->Ybt C root start q b ->Ybt C root start(DecCall k sh f args q) (YA(DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G.
assert(W:Qesb.Ymq3 root start).
{ intros p u A B;apply(S p u);[|exact B].
destruct p;try discriminate A;cbn[Qer3.hot];apply Bool.orb_true_iff;right;exact A. }
destruct args as[|x xs];[|exact(Ymq8 C root start _ _ _ _ _ _ _ _ W G)].
unfold Ymsp in G.
destruct(bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new"))%bool eqn:B0.
{ apply Bool.andb_true_iff in B0 as[K F0];apply bool_decide_spec in K,F0;subst k f;injection G as<-.
apply Ymq2;intros s body ls rt v z R Ms(vs&A&L&_)New.
apply S in R;[|vm_compute;reflexivity];destruct R as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Qer3.Ymnh en z v h(proj1 Ms)H New)as(H1&G1).
rewrite(Ytr z _(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Ytr s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia. }
destruct(bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new"))%bool eqn:B1.
{ apply Bool.andb_true_iff in B1 as[K F0];apply bool_decide_spec in K,F0;subst k f;injection G as<-.
apply Ymq2;intros s body ls rt v z R Ms(vs&A&L&_)New.
apply S in R;[|vm_compute;reflexivity];destruct R as(h&fp&sp&Ptr&O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh&_&_);destruct O as(Low&Top&_&_&_&Ah&_&_).
exact(conj Hh(conj Ah(conj Low Top))). }
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Qer3.msg_new_heap en z v h(proj1 Ms)H New)as(H1&G1).
rewrite(Ytr z _(proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(Ytr s h(proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia. }
exact(Ymq8 C root start _ _ _ _ _ _ _ _ W G).
Qed.
End Qeui.
Module Qeuj.
  Import Qby QaH Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Import Parameters.
Import QG Qak QY QgW QaX Qaq.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ QhI QaI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk QaG Qap.
Import Qck Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qca QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qb6 Qcy.
Import Qf0 QgI QgM QzZ QdI Qww.
Import QUk QgV.
Import ffi.
Import QmU Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ Qat Qby QN QT QJ Qag QG QY QaX Qac QaT Qaw Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ Qag QG QY Qac QaT Qaw Qab QaI QNI QYN Qb1F QlT Qxd QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qaq Qck QaH QG Qak.
Import asm.
Import panLang.
Import Qaf QiB QbX QaM QaI QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QZ.
Import alignment.
Import Qof QfF Qgk Qck.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH QG.
Import asm.
Import QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qb6 QiB QaH.
Import Qaq QbX.
Import Qck.
Import Qaa Qby QN QT QJ Qaf Qag QG QY QaX Qac QaT Qaw QZ QaI Qab Qat QtT Qof QfF Qgk Qas.
Import ffi.
Import QY QaX QaT Qaw QZ.
Import Qab Qat.
Import QKL QNI.
Import Qag Qac Qas.
Import Qaq Qck QaH Qak QiB QbX QaM QN QT QJ Qaf QG Qb1H QcD7 QaI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Qaf.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF Qck.
Import extra.
Import option.
Import list.
Import QZ Qof Qgk.
Import QY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt5 Qr5 QG Qaw Qab QZ Qh5 Qas QN QT QaX QkY QJ Qaf Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx Qaq QAR QcTJ Qa2 Qge Qcy Qb6 Qaw QeW QzA QcTN QcoR QcyL QaX QZg QGP Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx Qaq QY QAR QcTJ Qac Qa2 Qge Qaw QeW QcTN QcoR QcyL QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QbL QzA.
Import Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QY QAR QcTJ Qac Qa2 Qge QeW QcTN QcoR QcyL QaX QGP QdxU Qcn QcR Qej Qcl Qb6 Qcy QzA QWA QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL Qaa QcK QXH Qak Qag Qaq QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf Qj9 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI Qcxl Qcxj Qcxp QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL Qaa QcK QXH Qak Qag Qaq QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf Qj9 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QaI QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw QbL Qaa QcK QXH Qak Qag Qaq QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qaw QaG QaH Qgk QAi Qac QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby.
Import HostMemory.
Import QdI Qap.
Import alignment.
Import Qcvf Q4D QSb Qx9 QY1 Q5l Qxd Qclf Q22 Qcm0 Qaf Qj9.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QZg QaI Qgk QaH QaX QczQ QbL.
Import byte.
Import Qll QDe QpG QpI Qdx Qaw QdI QkF QiM Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QZ QT QJj Qaa Qap QaG Qac QJ Qab QY QN QG QFj QH8 Qag Qca QcK Qxd Qaf QE6 Qaq QjJ Qkm.
Import SiteTracker QoQ QiX QbF.
Import QJu Qf1 QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdI Qaf Qaq QJ QN Qak QAM Qa6o Qa2i QaA4 QdbW Qj9 QjF Qaci QdaH Qaa.
Import Qg2 QtU Qpy QY.
Import QaI Qac.
Import finite_map alist.
Import QN QT QJ Qaf Qaq Qck QaH QG Qak.
Import asm.
Import Qaf QiB QaM QaX QZ Qa2 Qa7 Qbe QbX Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qaw Qcy Qb6 Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qaa QdI Qab QaH Qck Qaf QG.
Import SourceSemantics.
Import Qak Qag Qaq QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx Qaq QY QAR QcTJ Qac Qa2 Qge Qcy Qb6 Qaw QeW QzA QcTN QcoR QcyL QaX QGP.
Import QcTQ QcJ IRBackCapBuilderShift QLq QczQ Q3W Qof.
Import QdaH QdbX QetI QecW QetM QetO Qetu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
  Theorem prologue_pairs_at(en:T):code en=Yi -> (forall c x args,reached prologue en c x ->YJ c(strlit "run_precompile")args ->frame_values x) ->Qdcr.pairs_ok prologue en.
Proof.
intros C Values.
refine(Qdcr.pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Y8 _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YzE)as ->by(rewrite(Qca.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply Qdcr.route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
Theorem covered_start_pairs:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->let start:=set_clock k s0 in forall sys x entry,reached QG.entry_call start Yae sys ->reached Yae sys Ycj x ->reached Ycj x YfO entry ->Yj entry=Yj x ->Qdcr.pairs_ok YfO entry).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Yei(Yab _ _ YmrS Qeu0.Ymrc))))).
intros input ctxt s0 k(D&Facts& ((_&Meter) &_) &Lengths&Sound)E start sys x entry Top At0 Ren Eqn.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call _ 0 U0 P0)as(U1&P1).
destruct(Ycd QG.entry_call _(0+1)U1 P1)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Top At0)as At.
pose proof(Yas _ _ _ _ At)as Tk;change(clock x<=k)in Tk.
refine(Qdcs.start_pairs entry(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Ren))_).
intros u Pro0 Eq1.
pose proof(reached_trans _ _ _ _ _ _ Ren Pro0)as Pro.
pose proof(eq_trans Eq1 Eqn)as Same.
pose proof(reached_trans _ _ _ _ _ _ At Pro)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
destruct(evaluate(prologue,u))as[r z0]eqn:Run.
pose proof(Ykim 3 s0 k prologue u r z0 E Ru Run)as Late.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
pose proof(Yas _ _ _ _ Pro)as Tu.
assert(NoErr:r<>Some panSem.Error).
{ intros ->;apply Sound;exact(YdMq panSem.Error _ _ _ _(or_intror eq_refl)Ru(f_equal fst Run)). }
destruct(Meter 0 U1 P1)as(((Res&_) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds&Ret2&_) &_).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
destruct(Seeds(0+1) (N.le_refl _))as(Set1&Au1&_).
pose proof(YiC _ _ Set1)as Set2.
destruct(launch_credit input ctxt s0 k sys x(0+1)D U1 P1 Pack Set2(proj1 Au1)Top At0 ltac:(lia))as(ev&rec&gas&Cap&Credit).
destruct(YiQN input ctxt s0 k x(0+1)D U1 P1 Set2(proj1 Au1)ltac:(lia)At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(Ev&Cur&_).
pose proof Credit as((Ev0&_) &Amount).
rewrite Ev in Ev0;injection Ev0 as<-.
assert(Above:forall child m,YF x child ->Yl u child 112=panSem.Word m ->~YiP u m ->Yfue u).
{ intros child m Ac Hm Busy;unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
refine(YmrN input ctxt s0 k(0+1)x u z0 r ev' rec' m D U1 P1(setter_tables_up _ _ _ _ Set1)ltac:(lia)ltac:(lia)_ At Ru Same Root Fr Lo Gap Run ltac:(lia)Hm Busy).
- lia.
- exact(YjRM _ 1(clock x-1)ltac:(lia)Ret2). }
destruct(YlrI start sys x(proj1 M)Top At0)as(p&msg&o&ls&rt&child&t&en&Cases&Ro&Ent&Open&Ep&Mo&Rp&Men&Gen&T1&T2).
destruct(YmrV input ctxt s0 k x u z0 p r msg D U1 P1 Seeds Ret2 ltac:(lia)Cases Pro Same Run NoErr Above)as(Low&Values).
destruct(Lengths sys en msg Top Rp Men ltac:(lia))as(n&Cn&Short).
destruct(YRZ input ctxt s0 k o ls rt t child 0 D U1 P1 Ro Ent Open(N.le_0_l _)msg Mo Low)as(_&Older).
assert(Cp:Yl p msg 96=panSem.Word n).
{ rewrite<-Cn;unfold Yl;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by(change scratchStart with 2952790016 in*;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(f_equal(fun d=>fst d(msg+n2w 96)%w)Gen). }
refine(prologue_pairs_at u(proj1 Mu)_).
intros c v args Av Hv.
destruct(Values c v args Av Hv)as(child0&Ac&C112&C96).
unfold YF in Ac;rewrite Ev in Ac;injection Ac as<-.
assert(Xu:forall q i,Yl u q i=Yl x q i)by(intros;unfold Yl;now rewrite(f_equal memory Same:memory u=memory x)).
assert(Gu:globals u=globals x)by exact(f_equal globals Same).
pose proof(YmrP input ctxt s0 k(0+1)x u r z0 ev' rec' msg D U1 P1 Set2 Au1 ltac:(lia)At Ev Cur Ru Same Run NoErr ltac:(lia) (eq_trans(Xu _ _)C112) (Above ev' msg Ev(eq_trans(Xu _ _)C112)))as Keep.
pose proof(prologue_cells u v c args(fun a=>w2n ev'<=w2n a)(proj1 Mu)Keep Av Hv)as Kept.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof.
assert(Vu:forall i,i<=200 ->Yl v ev' i=Yl x ev' i).
{ intros i Hi;rewrite<-Xu;unfold Yl;apply Kept;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yl x ev' 64)as[g]eqn:Cg.
exists ev',msg,n,g.
split;[rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mu)(proj1 prologue_keeps_active)Av)),Gu;exact Ev|].
split;[rewrite Vu by lia;exact C112|].
split;[rewrite C96;exact Cp|].
split;[rewrite Vu by lia;exact Cg|].
split;[lia|].
unfold spendable,Ybw in Amount;rewrite Cg in Amount;cbn[theWord]in Amount;lia.
Qed.
End Qeuj.
Module Qeuk.
  Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QG Qak QgW QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT QfF Qgk Qap.
Import Qck Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qat Qby QN QT QJ QG QaX QaT Qab QbX QtT.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ QG QaT Qab QNI QYN Qb1F QlT Qxd QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import panLang.
Import QiB QbX QaM QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QfF Qgk Qck.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qck QaH QG.
Import asm.
Import QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qck.
Import Qby QN QT QJ QG QaX QaT Qab Qat QtT QfF Qgk Qas.
Import ffi.
Import QaX QaT.
Import Qab Qat.
Import QKL QNI.
Import Qas.
Import Qck QaH Qak QiB QbX QaM QN QT QJ QG Qb1H QcD7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG.
Import asm.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF Qck.
Import extra.
Import option.
Import list.
Import Qgk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qt5 Qr5 QG Qab Qh5 Qas QN QT QaX QkY QJ.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QZg QGP.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QGP QdxU Qcl.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QGP QdxU Qcl QWA QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg Qcxl Qcxj Qcxp QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QY1 Q5l Qxd Qclf Q22 Qcm0 QeW.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QaX QZg QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qak QGS QJ QJm Qx9 QSb Qck QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN QG Qby.
Import HostMemory.
Import Qap.
Import alignment.
Import Qcvf Q4D QSb Qx9 QY1 Q5l Qxd Qclf Q22 Qcm0.
Import QfI QcU1 QLN Qa2.
Import Qat Qcwq QT8 QZg Qgk QaH QaX.
Import byte.
Import Qll QDe QpG QpI Qdx QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qap QJ Qab QN QG QFj QH8 QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QJu QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN Qak QAM Qa2i QdbW QjF Qaci.
Import Qg2 QtU Qpy.
Import finite_map alist.
Import QN QT QJ Qck QaH QG Qak.
Import asm.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QJ QaH QeG Qa2.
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
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab QaH Qck QG.
Import SourceSemantics.
Import Qak QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx QAR QcTJ Qa2 QeW QcTN QcoR QcyL QaX QGP.
Import QcTQ QcJ IRBackCapBuilderShift QLq.
Import QdbX QetI QetM QetO Qetu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Import Qeuj.
  Theorem transaction_pairs:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys s en,reached QG.entry_call start Yae sys ->reached Yae sys Ycj s ->reached Ycj s YfO en ->Yj en=Yj s ->Qdcr.pairs_ok YfO en).
Proof.
refine(YRr 3 _ _ covered_start_pairs _).
intros input ctxt s0 k C B start sys s en H1 H2 H3 Same e Re.
exact(B(raised 3 sys)(raised 3 s)(raised 3 en)(Yvq 3 _ _ _ _ H1)(Yvq 3 _ _ _ _ H2)(Yvq 3 _ _ _ _ H3)Same(raised 3 e)(Yvq 3 _ _ _ _ Re)).
Qed.
End Qeuk.
Module Qeul.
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
Import extra.
Import alist.
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QcQl QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc Qav QaX QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT Qaf.
Import panSem.
Import Qas QT QJ Qab QN QaT Qap Qa9 Qat QbaY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import Qjq QrL QdKz Qcn QcR Qfl Qsu QCY QN QT QJ Qcp6 Qaf QbX QeW QsG Ql1 Q8e Qav SiteTracker FrameIterationWork.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
    Local Definition Ymsr:list funname:=Eval vm_compute in grow_preparation 30(source_callees(Yh guestFn_run_precompile)).
Local Definition Ymss(f:funname):bool:=existsb(fun g=>bool_decide(f=g))Ymsr.
Example precompile_routes:forallb(YaD union_header Ymss)(functions guestAst)=true/\excludes_site union_header Ymss(Yh guestFn_run_precompile)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ymst:YmP(Yh guestFn_run_precompile)(Yh guestFn_htab_union_into)YkeK.
Proof.
refine(Ya8 _ _ _ Ycn).
intros input ctxt s0 k Facts s At en r t j Inside;exfalso.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct precompile_routes as(R1&R2).
pose proof(YaR _ _ R1 _ _ _ _(YN _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)R2 Inside)as No;discriminate No.
Qed.
End Qeul.
Module Qeum.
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
Import QJ Qcg QeC Qfo QdjX QiA QlQ Qdjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QeuM QdOu.
Definition Ymsu:=Eval vm_compute in match rollback_quote warm_body with Some n=>n|None=>0 end.
Definition key_fee:=Eval vm_compute in match rollback_quote Ykpr with Some n=>n|None=>0 end.
Print Ymsu.
Print key_fee.
Local Opaque rollback_rows awalk reef_rows reef_loops.
End Qeum.
Module Qeun.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qsj QlT Qyj QFF QSB QvG.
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
Import QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J QdOt QdOu.
Open Scope N_scope.
  Import Qdpt QdjX Qcg.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
End Loops.
End Qeun.
Module Qeuo.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ Qzy.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 Q9F.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qeh6.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
  Definition better_fee:N:=300+Qdhl.leaf_fee.
Print better_fee.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
  Definition base_names:=(strlit "record_pre_state_read",[top])::(strlit "warm_address",[top])::(List.firstn 6 auth_names++List.map(fun f=>(strlit f,tops f)) ["jset";"set_account";"destroy_account";"modify_state_commit"])%list.
Definition base_plan:=Yel 690000000000(known(YbL extras)sharp_rows)Yea 200 base_names[(strlit "destroy_storage",([top],8000000000000));(strlit "htab_set",([top;top;top],QM3.YmN));(strlit "get_code",([top;top],Qdm4.code_price));(strlit "ws_get_account_optional",([top],better_fee))].
  Definition base_rates:list YbJ:=Eval vm_compute in base_plan.
Lemma base_rates_ok:base_plan=base_rates.
Proof. vm_cast_no_check(eq_refl base_rates). Qed.
Definition base_walk:=walk 690000000000(known(YbL extras)sharp_rows)Yea base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk QedQ.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk QedQ.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in QedQ.code_steps+(84+(tail_price-690000000000*32)).
Definition nonce_row:N:=Eval vm_compute in QedQ.Yltu+(account_price+(1+(copy_flat+(nonce_price-690000000000*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk 690000000000(known(YbL extras)sharp_rows)Yea auth_rates 200[].
Import Qcg QdpS QjS.
Definition auth_byte:N:=690000000000.
Lemma tail_checked:base_walk QedQ.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QedQ.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QDY.Yrk YP7 QedQ.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaI YP7(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
Print code_row. Print nonce_row. Eval vm_compute in Qdm4.code_price.
End Qeuo.
Module Qeup.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qv7 Qag Qcu Qap QbJR QbJO QyN QY QJ Qaf QG QcK QbFD QN QT QbFE Qac Qaw QF4 QaF2 QCr Q4J Q17 QbP1 Qch Q0u Q6p QaH.
Import finite_map alist.
Import asm.
Import HostMemory.
Import Qat Qa9 QaQ QaM QY QJ Qab Qac QvP Qh5 Qaf.
Import words alignment.
Import lemmas.
Import extra.
Import SourceSemantics.
Import Qsj QlT Qyj Qaw QFF Qag QSB QvG QbL QaI QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QaM QcJ QJ Qab Qaw Qac Qsj Q8z QJ3 QDo QvG QTO QeW.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qby QaQ QdO QaT Qat ProtectedGlobal Qaw QaM QFu QET Qh5 SiteTracker QbX Qag Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qej Qcy Qb6 QbL QTO QdOt QdOu Qenj Qenk Qenq Qens QbdR QSf Qas QT Qav Qap QJ QN QbdT Qac QY Qaf Qab QCO QbdS QG QaI QbSV QbF.
Import QbSU ReachKey Q1c.
Import Parameters.
Import QYI Qll QZP Q0V.
Import Qaf QZO QYe QXG Q0b QO0 Qhl Qbr QaT Q0Q QR6 QEF Qra QSr QL7 Qa7 QkF Qat QHf QT QbF Qbu Qac Qab QX7 QlZ Q09 QY Qas Qag Qap QJ QyE QoQ QN QG Q1i QXf QTK Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker Qsz Qdl.
Import Qav.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import SourceSemantics.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1 QkQ.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QbL QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp Qac QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qag Qch Qca Qcu Qil QiK QnN QmD Qn2 QbF QaH Qac Qbr QmV QjF Qna Qaf QY Qng Qaw.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qrn Qrt Qrk Qqg QtX Qb6 QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QcR Qej Qcy Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import Qux QtI QyF QAO QxZ Qav QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QE6 QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qag Qch Qca Qil QiK QnN QmD Qn2 QbF QaH Qac Qbr QmV QjF Qna Qaf QY Qng Qaw.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qrn Qrt Qrk Qqg QtX Qb6 QsG QeW Qmz QcK QkQ Qcl Qcn QcR Qej Qcy.
Import Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat Qux QtI Qcu Qkm.
Import QAM QxZ QlM Qsz Quo Qav.
Import ListNotations.
Import Qf1 Qoj QiA Qcg Qhf QAM Qsz.
Import Qenj Qens QbQp QcT3 QbP1 Q6p QbJR QbJO QnC.
Import IRBackCapBuilderShift Qcl Qcn QcR Qej QTD.
Import QcTA QaF2 QbJR QcT3 QCr Qcu QuO.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition inner_names:list funname:=Eval vm_compute in YjQ deleg.
Example insert_scopes:excludes_site set_mark(in_list inner_names)deleg=true/\set_mark setb=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ymsv {F}(s u:state 64 F):code s=Yi ->Yfj6 deleg s ->reached deleg s setb u ->set_ok u.
Proof.
intros C Lay At;destruct insert_scopes as(K1&K2);destruct own_checked as(K3&_).
destruct(YmO[strlit "htab_set"]set_mark(in_list inner_names)ltac:(vm_compute;reflexivity)deleg s setb u C K1 At K2)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Lay c x(strlit "htab_set")args b ls rt L Here ltac:(vm_compute;reflexivity)En)as Rd.
destruct(bool_decide(strlit "htab_set"=strlit "htab_del"))eqn:Bd in Rd;[apply bool_decide_spec in Bd;discriminate Bd|];clear Bd.
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ L).
assert(Eb:b=setb)by(pose proof(Qca.entry_body _ _ _ _ _ _ Cx En)as Eb;first[exact Eb|exact(eq_sym Eb)]);subst b.
rewrite(Yor setb(set_locals ls(dec_clock x))u K3 K2 Cx In);exact Rd.
Qed.
Theorem Ymsw:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall s u,reached QG.entry_call(set_clock k s0)deleg s ->reached deleg s setb u ->set_ok u).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)E s u Rs Ru.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
set(start:=set_clock k s0)in*.
destruct(Yfa start M Bs(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(Ymj5 start s(proj1 M)Rs)as(depth&Rd&Tail).
destruct(Yg3r start depth(proj1 M)Rd)as(prep&Rp&Rpd&Same).
pose proof(late_everywhere 3 s0 k E)as Late.
assert(Ts:3<=clock depth)by exact(late_start _ _ _(Late _ depth Rd)).
pose proof(Yas _ _ _ _ Rpd)as Tp.
assert(Ck:clock depth<=k)by(pose proof(Yas _ _ _ _ Rd)as X;exact X).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_&Auth&_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(Yvd input ctxt s0 k(0+1+1)D U1 P1 Seeds1)as Systems1.
destruct(Ymib input ctxt s0 k depth(0+1)D U1 P1(Ymiu input ctxt s0 k(0+1)D U1 P1 Rest) (fun x msg Rx Tx Nx=>Ymic input ctxt s0 k(0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx)Rd ltac:(lia))as(ev&msg&te&Active&Frame&Cm&Cases).
pose proof(path_mapped _ _ _ _ M Rd)as Md.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Md);apply(Qbr.Ycr depth ev _ Md Frame);[lia|reflexivity|lia|reflexivity]).
destruct(YfAW depth s ev msg Md Active Cells Cm Tail)as(te' &count&Te&Count&Pos).
destruct Cases as[(_&_&Ct&Zero)|((Sized&_&Ct&_) &_)].
{ exfalso;rewrite Ct in Te;injection Te as<-;rewrite Zero in Count;injection Count as<-;exact(Pos eq_refl). }
assert(Low:scratchStart<=w2n ev)by exact(proj1 Frame).
assert(Raw:YiPJ depth).
{ refine(proj1 Auth prep depth Rp(N.le_0_l _)Rpd Same _).
pose proof(Late _ prep Rp)as X;destruct(evaluate(preparation,prep))as[r9 t9]eqn:Run9;pose proof(X r9 t9 Run9)as Y;cbn[snd];lia. }
destruct(Raw ev msg te' count Active Low(proj1 Cells)Cm Sized Te Count Pos s Tail)as(Recipient&Inputs).
assert(Dom:memaddrs depth(ev+n2w 112)%w)by(rewrite(proj2 Md);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg06 depth s ev msg Md Active Dom Cm Tail Recipient)as Seed.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ depth _ _(proj1 Md)depth_keeps_active Tail))Active)as Active1.
pose proof(YiPq start depth 0 M Bs U0 P0 Rd(N.le_0_l _))as Arena.
pose proof(YfjF input ctxt s0 k s D Rs(YiPG input ctxt s0 k s ev D Rs Active1 Low(proj1 Cells) (fun v V=>YbrG start depth v Yw0 M Bs Rd Arena(reached_trans _ _ _ _ _ _ Tail V)eq_refl)Seed Inputs))as Tables.
exact(Ymsv s u(YN _ _(proj1 M)_ _ Rs)Tables Ru).
Qed.
Theorem Ymsx:covered_starts(fun _ _ s0 k=>forall s u,reached QG.entry_call(set_clock k s0)deleg s ->reached deleg s setb u ->set_ok u).
Proof.
refine(YRr 3 _ _ Ymsw _).
intros input ctxt s0 k Cm All s u Rs Ru.
destruct(All(raised 3 s)(raised 3 u)(Yvq 3 _ _ _ _ Rs)(Yvq 3 _ _ _ _ Ru))as(hp&r&X).
destruct X as(A&B&C&E&G);exists hp,r;split;[exact A|split;[exact B|split;[exact C|split;[exact E|]]]].
exact(QRV.Yv5(raised 3 u)u hp r eq_refl G).
Qed.
End Qeup.
Module Qeuq.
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
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QnC Qat QiA Qmz Qoj Qav QbY Qhf QeC QM3 QTD Qeup.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qav QT QN QbY Qds Qcg QiA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_ws_get_account_optional).
Import QSs QAM.
Definition acct_mark(p:prog 64):bool:=Yj2 p setb.
Definition acct_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "ws_get_account_optional"].
Definition acct_safe f:=negb(in_list acct_users f).
Example acct_closed:forallb(YaD acct_mark acct_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition insert_catch(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))f _=>negb(Ydc tag evm_tag||acct_safe f) |_=>false end.
Example YkLl:forallb(YaD insert_catch(in_list inner_names))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example inner_root:excludes_site insert_catch(in_list inner_names)deleg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_edge {F} p(s:state 64 F)q u:code s=Yi ->insert_catch p=false ->child_run p s q u ->alive(fst(evaluate(p,s)))=true ->alive(fst(evaluate(q,u)))=true \/excludes_site acct_mark acct_safe q=true.
Proof.
intros C Safe Edge;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0);unfold set_var;destruct(evaluate(p,_));auto.
- destruct(evaluate(p,s))as[[[]|]z];cbn;auto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct(acct_safe f)eqn:Off.
{ intros;right;exact(YeI _ _ acct_closed s f args body ls rt C H Off). }
destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[| | | |v|tag exn|ev]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity| |discriminate 1|intros;left;reflexivity].
destruct kind as[[dst[[label[key h]]|]]|];try solve[intro A;left;exact A].
cbn[insert_catch]in Safe;rewrite Off,Bool.orb_false_r in Safe.
apply Bool.negb_false_iff in Safe.
destruct(Yc8 label evm_tag);[subst label|discriminate].
destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst;intros;left;reflexivity|].
intro A;left;exact A.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity|intro A;left;exact A|discriminate 1|intros;left;reflexivity].
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[]|]z];cbn;auto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2;destruct H3 as[->| ->];auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem account_alive {F}(s u:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->reached deleg s setb u ->alive(fst(evaluate(setb,u)))=true.
Proof.
intros Code Al At.
assert(I:forall p v,reached deleg s p v ->alive(fst(evaluate(p,v)))=true \/excludes_site acct_mark acct_safe p=true).
{ intros p v R;induction R as[|a x b y R IH Edge];[left;exact Al|].
pose proof(YN _ _ Code _ _ R)as C.
destruct IH as[A|X].
- exact(insert_edge _ _ _ _ C(YaR _ _ YkLl _ _ _ _ Code inner_root R)Edge A).
- right;exact(Yy5 _ _ acct_closed _ _ _ _ C Edge X). }
destruct(I _ _ At)as[A|X];[exact A|].
vm_compute in X;discriminate.
Qed.
Definition cheap_row:YbJ:=(strlit "ws_get_account_optional",([top],300+Qdhl.leaf_fee)).
Theorem cheap_row_paid {F} (s:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->Yb2 475000000000 deleg s cheap_row.
Proof.
intros Code Al ps p sh Lookup e vs Re Me He _ _ _ r t k E Nt W.
change(fst cheap_row)with(strlit "ws_get_account_optional")in Lookup.
rewrite Qdhl.acct_known in Lookup;injection Lookup as<- <- <-.
assert(Au:alive r=true)by exact(eq_trans(f_equal(fun q=>alive(fst q))(eq_sym E))(account_alive s e Code Al Re)).
pose proof(QdhV.pays_done 475000000000 Qdhl.no_account e _ _ 0(QdwV.acct_pays 475000000000 e 0 ltac:(vm_compute;discriminate)Me He)r t k E Nt W Au)as[Y Z].
unfold owed;rewrite(YkZ3 r Au);exact(conj Y(fun _=>Z)).
Qed.
End Qeuq.
Module Qeur.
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
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QnC Qat QiA Qmz Qoj Qav QbY Qhf QeC QM3 QTD Qeup.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qav QT QN QbY Qds Qcg QiA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Definition insert_catch(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))f _=>negb(Ydc tag evm_tag||YlJn f) |_=>false end.
Example YkLl:forallb(YaD insert_catch(in_list inner_names))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example inner_root:excludes_site insert_catch(in_list inner_names)deleg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_edge {F} p(s:state 64 F)q u:code s=Yi ->insert_catch p=false ->child_run p s q u ->alive(fst(evaluate(p,s)))=true ->alive(fst(evaluate(q,u)))=true \/excludes_site set_mark YlJn q=true.
Proof.
intros C Safe Edge;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0);unfold set_var;destruct(evaluate(p,_));auto.
- destruct(evaluate(p,s))as[[[]|]z];cbn;auto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct(YlJn f)eqn:Off.
{ intros;right;exact(YeI _ _ set_closed s f args body ls rt C H Off). }
destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[| | | |v|tag exn|ev]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity| |discriminate 1|intros;left;reflexivity].
destruct kind as[[dst[[label[key h]]|]]|];try solve[intro A;left;exact A].
cbn[insert_catch]in Safe;rewrite Off,Bool.orb_false_r in Safe.
apply Bool.negb_false_iff in Safe.
destruct(Yc8 label evm_tag);[subst label|discriminate].
destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst;intros;left;reflexivity|].
intro A;left;exact A.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity|intro A;left;exact A|discriminate 1|intros;left;reflexivity].
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[]|]z];cbn;auto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2;destruct H3 as[->| ->];auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem insertion_alive {F}(s u:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->reached deleg s setb u ->alive(fst(evaluate(setb,u)))=true.
Proof.
intros Code Al At.
assert(I:forall p v,reached deleg s p v ->alive(fst(evaluate(p,v)))=true \/excludes_site set_mark YlJn p=true).
{ intros p v R;induction R as[|a x b y R IH Edge];[left;exact Al|].
pose proof(YN _ _ Code _ _ R)as C.
destruct IH as[A|X].
- exact(insert_edge _ _ _ _ C(YaR _ _ YkLl _ _ _ _ Code inner_root R)Edge A).
- right;exact(Yy5 _ _ set_closed _ _ _ _ C Edge X). }
destruct(I _ _ At)as[A|X];[exact A|].
vm_compute in X;discriminate.
Qed.
Definition ready_row:YbJ:=(strlit "htab_set",([top;top;top],YmN)).
Theorem Ymsy {F} C(s:state 64 F):12<=C ->code s=Yi ->alive(fst(evaluate(deleg,s)))=true -> (forall u,reached deleg s setb u ->set_ok u) ->Yb2 C deleg s ready_row.
Proof.
intros Rate Code Al Ok ps body sh D u vs At M H Lo Sh _ r t k E Nt W;cbn[fst snd ready_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One);(strlit "value",panLang.One)],(setb,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
assert(Au:alive r=true)by exact(eq_trans(f_equal(fun q=>alive(fst q))(eq_sym E))(insertion_alive s u Code Al At)).
destruct vs as[|a[|b[|c[|]]]];cbn[List.map snd]in Sh;try discriminate Sh.
assert(Sc:shape_of c=panLang.One)by congruence.
destruct c;cbn[shape_of]in Sc;try discriminate Sc.
destruct(Ok u At)as(hp&q&Rd).
assert(X:Ycl C u setb YmN).
{ refine(YkbU C u hp q _ Rate Rd H _);rewrite Lo;reflexivity. }
destruct(X r t k E Nt W Au)as[Y Z].
unfold owed;rewrite(YkZ3 r Au);exact(conj Y(fun _=>Z)).
Qed.
End Qeur.
Module Qeus.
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
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QnC Qat QiA Qmz Qoj Qav QbY Qhf QeC QM3 QTD Qeup.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qav QT QN QbY Qds Qcg QiA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_ws_get_account_optional).
Import QSs QAM.
Definition acct_mark(p:prog 64):bool:=Yj2 p setb.
Definition acct_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "ws_get_account_optional"].
Definition acct_safe f:=negb(in_list acct_users f).
Example acct_closed:forallb(YaD acct_mark acct_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition insert_catch(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))f _=>negb(Ydc tag evm_tag||acct_safe f) |_=>false end.
Example YkLl:forallb(YaD insert_catch(in_list inner_names))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example inner_root:excludes_site insert_catch(in_list inner_names)deleg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_edge {F} p(s:state 64 F)q u:code s=Yi ->insert_catch p=false ->child_run p s q u ->alive(fst(evaluate(p,s)))=true ->alive(fst(evaluate(q,u)))=true \/excludes_site acct_mark acct_safe q=true.
Proof.
intros C Safe Edge;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0);unfold set_var;destruct(evaluate(p,_));auto.
- destruct(evaluate(p,s))as[[[]|]z];cbn;auto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct(acct_safe f)eqn:Off.
{ intros;right;exact(YeI _ _ acct_closed s f args body ls rt C H Off). }
destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[| | | |v|tag exn|ev]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity| |discriminate 1|intros;left;reflexivity].
destruct kind as[[dst[[label[key h]]|]]|];try solve[intro A;left;exact A].
cbn[insert_catch]in Safe;rewrite Off,Bool.orb_false_r in Safe.
apply Bool.negb_false_iff in Safe.
destruct(Yc8 label evm_tag);[subst label|discriminate].
destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst;intros;left;reflexivity|].
intro A;left;exact A.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity|intro A;left;exact A|discriminate 1|intros;left;reflexivity].
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[]|]z];cbn;auto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2;destruct H3 as[->| ->];auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem account_alive {F}(s u:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->reached deleg s setb u ->alive(fst(evaluate(setb,u)))=true.
Proof.
intros Code Al At.
assert(I:forall p v,reached deleg s p v ->alive(fst(evaluate(p,v)))=true \/excludes_site acct_mark acct_safe p=true).
{ intros p v R;induction R as[|a x b y R IH Edge];[left;exact Al|].
pose proof(YN _ _ Code _ _ R)as C.
destruct IH as[A|X].
- exact(insert_edge _ _ _ _ C(YaR _ _ YkLl _ _ _ _ Code inner_root R)Edge A).
- right;exact(Yy5 _ _ acct_closed _ _ _ _ C Edge X). }
destruct(I _ _ At)as[A|X];[exact A|].
vm_compute in X;discriminate.
Qed.
Definition cheap_row:YbJ:=(strlit "ws_get_account_optional",([top],300+Qdhl.leaf_fee)).
Theorem cheap_row_paid {F} (s:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->Yb2 690000000000 deleg s cheap_row.
Proof.
intros Code Al ps p sh Lookup e vs Re Me He _ _ _ r t k E Nt W.
change(fst cheap_row)with(strlit "ws_get_account_optional")in Lookup.
rewrite Qdhl.acct_known in Lookup;injection Lookup as<- <- <-.
assert(Au:alive r=true)by exact(eq_trans(f_equal(fun q=>alive(fst q))(eq_sym E))(account_alive s e Code Al Re)).
pose proof(QdhV.pays_done 690000000000 Qdhl.no_account e _ _ 0(QdmE.acct_pays 690000000000 e 0 ltac:(vm_compute;discriminate)Me He)r t k E Nt W Au)as[Y Z].
unfold owed;rewrite(YkZ3 r Au);exact(conj Y(fun _=>Z)).
Qed.
End Qeus.
Module Qeut.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 Q9F.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
Import Qcg QjS Qenh Qenu.
  Local Opaque Qeo3.capped_rate.
Import Qeo8.
Local Abbreviation jb:=(Yh guestFn_jset).
Local Abbreviation db:=(Yh guestFn_set_delegation).
Import Qg3 QrN QeC.
Definition Ymsz:YbJ:=(strlit "memeq",([top;top;(32,32)],1820)).
Lemma equal_paid {F} C root(s:state 64 F):Yb2 C root s Ymsz.
Proof.
intros ps b sh D e vs Re M H L Sh Range r t k E Nt W.
change(fst Ymsz)with(strlit "memeq")in D.
assert(Fn:body_of(FLOOKUP Yi(strlit "memeq"))=Yh guestFn_memeq)by(vm_compute;reflexivity).
assert(Eb:b=Yh guestFn_memeq)by exact(eq_trans(f_equal body_of(eq_sym D))Fn);subst b.
assert(B:match vs with[_;_;panSem.Val(Word n)]=>Y0l(w2n n)|_=>0 end<=1820).
{ change(List.Forall2 ranged[top;top;(32,32)]vs)in Range.
inversion Range;subst;match goal with A:List.Forall2 _[top;(32,32)]_|-_=>inversion A;subst end.
match goal with A:List.Forall2 _[(32,32)]_|-_=>inversion A;subst end.
match goal with A:List.Forall2 _[]_|-_=>inversion A;subst end.
match goal with A:ranged(32,32) ?v|-_=>destruct v as[[n]| |];try apply N.le_0_l;change(32<=w2n n/\w2n n<=32)in A;replace(w2n n)with 32 by lia;exact(N.le_refl _)end. }
pose proof(YhwU F ps _ sh D e _ vs(fun n=>n<=1820)(fun _ _ n=>n<=1820)M(Qg3.YB4 F e)L Sh(conj(fun j P=>N.le_trans _ _ _ P B)(fun _ _ j P _=>N.le_trans _ _ _ P B))r t k E Nt W)as Out.
assert(Le:k<=1820)by(destruct r as[[]|];try exact Out;destruct Out as(? &_&K);exact K).
change(snd(snd Ymsz))with 1820.
assert(Ok:floor_ok(Yh guestFn_memeq)=true)by(vm_compute;reflexivity).
unfold owed;destruct(resumes r)eqn:R;[destruct(YdS _ _ _ _ Ok M H E R);split;[nia|auto]|split;[lia|discriminate]].
Qed.
End Qeut.
Module Qeuu.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 Q9F.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qeh6.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
Import Qcg QjS Qenh Qenu.
  Local Opaque Qeo3.capped_rate.
Import Qeo8 QTD.
Local Abbreviation jb:=(Yh guestFn_jset).
Local Abbreviation db:=(Yh guestFn_set_delegation).
Local Abbreviation codeb:=(Yh guestFn_get_code).
Definition read_rows:list YbJ:=[Qeut.Ymsz;Qeur.ready_row; (strlit "htab_get",([top;top],Qdm4.get_price));(strlit "sk_make",([top;top],1700));(strlit "ws_get_code",([top],1255862680235))].
Definition Ymt0:=walk 475000000000(known(YbL extras)sharp_rows)Yea read_rows 200[]codeb.
Definition code_paid:N:=Eval vm_compute in match Ymt0 with Some n=>n|None=>0 end.
Print code_paid.
Lemma code_ok:Ymt0=Some code_paid.
Proof. vm_cast_no_check(eq_refl(Some code_paid)). Qed.
Theorem Ymt1 {F} (s:state 64 F):mapped s ->QiA.alive(fst(evaluate(db,s)))=true ->List.Forall(YaW db s)extras -> (forall u,reached db s(Yh guestFn_htab_set)u ->set_ok u) ->Ybt 475000000000 db s codeb code_paid.
Proof.
intros M A Ge Ready.
assert(Rs:List.Forall(Yb2 475000000000 db s)read_rows).
{ constructor;[apply Qeut.equal_paid|]. constructor;[exact(Qeur.Ymsy 475000000000 s ltac:(vm_compute;discriminate)(proj1 M)A Ready)|].
constructor;[|constructor;[|constructor;[|constructor]]].
- intros ps body sh D sx vs Re Mt H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "htab_get"))=Yh guestFn_htab_get)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_htab_get)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yri 475000000000 _ _(Yh guestFn_htab_get)_ ltac:(vm_compute;reflexivity)(Ydr _ _ _ _(Qdm4.YlVp _))sx Re Mt H).
- intros ps body sh D sx vs Re Mt H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "sk_make"))=Yh guestFn_sk_make)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_sk_make)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yri 475000000000 _ _(Yh guestFn_sk_make)_ ltac:(vm_compute;reflexivity)(Ydr _ _ _ _(QdL8.key_budget _))sx Re Mt H).
- intros ps body sh D sx vs Re Mt H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "ws_get_code"))=Yh guestFn_ws_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_ws_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yri 475000000000 _ _(Yh guestFn_ws_get_code)_ ltac:(vm_compute;reflexivity)(Ydr _ _ _ _(Qdm4.YlVt _))sx Re Mt H).
}
intros e R Me He.
exact(Qhf.walk_ok 475000000000 _ Yea _ _ _(Yhp _ _ _ Ge) (YiE _ _)Rs 200%nat codeb[]code_paid e code_ok R Me He(QeC.knows_none _ e)).
Qed.
Eval vm_compute in Qdm4.code_price.
End Qeuu.
Module Qeuv.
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
Import QaP QeQ QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ Qav.
Import alist.
Import Qhf.
Import QpU QnC Qat QiA Qmz Qoj Qav QbY Qhf QeC QM3 QTD Qeup.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qav QT QN QQ QbY Qds Qcg QiA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Local Abbreviation setb:=(Yh guestFn_get_account).
Import QSs QAM.
Definition acct_mark(p:prog 64):bool:=Yj2 p setb.
Definition acct_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account"].
Definition acct_safe f:=negb(in_list acct_users f).
Example acct_closed:forallb(YaD acct_mark acct_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition insert_catch(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))f _=>negb(Ydc tag evm_tag||acct_safe f) |_=>false end.
Example YkLl:forallb(YaD insert_catch(in_list inner_names))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example inner_root:excludes_site insert_catch(in_list inner_names)deleg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_edge {F} p(s:state 64 F)q u:code s=Yi ->insert_catch p=false ->child_run p s q u ->alive(fst(evaluate(p,s)))=true ->alive(fst(evaluate(q,u)))=true \/excludes_site acct_mark acct_safe q=true.
Proof.
intros C Safe Edge;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0);unfold set_var;destruct(evaluate(p,_));auto.
- destruct(evaluate(p,s))as[[[]|]z];cbn;auto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct(acct_safe f)eqn:Off.
{ intros;right;exact(YeI _ _ acct_closed s f args body ls rt C H Off). }
destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[| | | |v|tag exn|ev]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity| |discriminate 1|intros;left;reflexivity].
destruct kind as[[dst[[label[key h]]|]]|];try solve[intro A;left;exact A].
cbn[insert_catch]in Safe;rewrite Off,Bool.orb_false_r in Safe.
apply Bool.negb_false_iff in Safe.
destruct(Yc8 label evm_tag);[subst label|discriminate].
destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst;intros;left;reflexivity|].
intro A;left;exact A.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity|intro A;left;exact A|discriminate 1|intros;left;reflexivity].
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[]|]z];cbn;auto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2;destruct H3 as[->| ->];auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem account_alive {F}(s u:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->reached deleg s setb u ->alive(fst(evaluate(setb,u)))=true.
Proof.
intros Code Al At.
assert(I:forall p v,reached deleg s p v ->alive(fst(evaluate(p,v)))=true \/excludes_site acct_mark acct_safe p=true).
{ intros p v R;induction R as[|a x b y R IH Edge];[left;exact Al|].
pose proof(YN _ _ Code _ _ R)as C.
destruct IH as[A|X].
- exact(insert_edge _ _ _ _ C(YaR _ _ YkLl _ _ _ _ Code inner_root R)Edge A).
- right;exact(Yy5 _ _ acct_closed _ _ _ _ C Edge X). }
destruct(I _ _ At)as[A|X];[exact A|].
vm_compute in X;discriminate.
Qed.
Lemma get_end {F}(s t:state 64 F)r:mapped s ->evaluate(setb,s)=(r,t) ->alive r=true ->exists v,r=Some(panSem.Return v).
Proof.
intros M E A.
assert(P:QdW1.plain_end r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try discriminate A;try exact Logic.I.
change(Qds.Ydc tag(strlit "EvmErr")=true)in A.
destruct(Qds.Yc8 tag(strlit "EvmErr"))as[->|_];[exfalso|discriminate A].
exact(Qf2.YjH(setb,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ E ex eq_refl). }
cbn[Yh guestFn_get_account body]in E.
destruct(QdW1.bind_inv _ _ _ _ _ _ _ _ E P)as(body1&ls&rt&w&x&y&_&_&J&_).
destruct(QdW1.Yl7u _ _ _ _ _ J)as[(u&_&Ret)|(Gate&Nz)].
- rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;repeat match type of Ret with context[match ?d with _=>_ end]=>destruct d end;injection Ret as<- _;try contradiction;eexists;reflexivity.
- exfalso;rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate.
destruct(eval _ _)as[[[g]| |]|];try solve[injection Gate as<- _;contradiction].
destruct(bool_decide(g=n2w 0));cbn[negb]in Gate;rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;repeat match type of Gate with context[match ?d with _=>_ end]=>destruct d end;injection Gate as<- _;try contradiction;exact(Nz eq_refl).
Qed.
Definition Ymt2:YbJ:=(strlit "get_account",([top],7900000000000)).
Lemma Ymt3:QdwW.get_fee+QdwW.get_rate*56<=7900000000000+475000000000*56.
Proof. vm_compute;discriminate. Qed.
Lemma Ymt4:QdwT.ask_fee<=7900000000000.
Proof. vm_compute;discriminate. Qed.
Theorem Ymt5 {F} (s:state 64 F):code s=Yi ->alive(fst(evaluate(deleg,s)))=true ->Yb2 475000000000 deleg s Ymt2.
Proof.
intros Code Al ps p sh Lookup e vs Re Me He _ _ _ r t k E Nt W.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "get_account"))=Some setb)by(vm_compute;reflexivity).
change(fst Ymt2)with(strlit "get_account")in Lookup.
rewrite Lookup in Fn;injection Fn as ->.
assert(Au:alive r=true)by exact(eq_trans(f_equal(fun q=>alive(fst q))(eq_sym E))(account_alive s e Code Al Re)).
destruct(get_end e t r Me E Au)as[v ->].
destruct(QdwW.get_paid deleg s e Re Me He _ _ _ E Nt W Au)as[Y Z].
pose proof(QdwT.get_split _ _ _ _ Me He E W)as X.
split;[|exact(fun _=>Z)].
change(k+475000000000*room t<=7900000000000+475000000000*room e).
pose proof Ymt3 as D;pose proof Ymt4 as L.
unfold QdwR.YllT,QdwW.get_rate in*.
destruct X as[X|X];[|lia].
pose proof(proj1(Qcg.YdS setb e t _ ltac:(vm_compute;reflexivity)Me He E eq_refl));lia.
Qed.
End Qeuv.
Module Qeuw.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qwb QJ Qzy.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 Q9F.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qeh6.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
  Definition better_fee:N:=300+Qdhl.leaf_fee.
Print better_fee.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
  Definition base_names:=(strlit "record_pre_state_read",[top])::(strlit "warm_address",[top])::(List.firstn 3 auth_names++List.skipn 4(List.firstn 6 auth_names) ++List.map(fun f=>(strlit f,tops f)) ["jset";"set_account";"destroy_account";"modify_state_commit"])%list.
Definition base_plan:=Yel 475000000000(known(YbL extras)sharp_rows)Yea 200 base_names[(strlit "htab_get",([top;top],Qdm4.get_price));(strlit "destroy_storage",([top],8000000000000));(strlit "htab_set",([top;top;top],QM3.YmN));(strlit "get_code",([top;top],Qeuu.code_paid));(strlit "ws_get_account_optional",([top],better_fee));Qeuv.Ymt2].
  Definition base_rates:list YbJ:=Eval vm_compute in base_plan.
Lemma base_rates_ok:base_plan=base_rates.
Proof. vm_cast_no_check(eq_refl base_rates). Qed.
Definition base_walk:=walk 475000000000(known(YbL extras)sharp_rows)Yea base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk QedQ.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk QedQ.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in QedQ.code_steps+(84+(tail_price-475000000000*32)).
Definition nonce_row:N:=Eval vm_compute in QedQ.Yltu+(account_price+(1+(copy_flat+(nonce_price-475000000000*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk 475000000000(known(YbL extras)sharp_rows)Yea auth_rates 200[].
Import Qcg QdpS QjS.
Definition auth_byte:N:=475000000000.
Lemma tail_checked:base_walk QedQ.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QedQ.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QDY.Yrk YP7 QedQ.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaI YP7(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
Print code_row. Print nonce_row. Eval vm_compute in Qeuu.code_paid.
End Qeuw.
Module Qeux.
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
Import QT Qao QN Qk9 QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg.
Open Scope N_scope.
Import QAf.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qenv Qeny QejK QzV.
Section Calculator.
Variable quote flat:prog 64 ->option N.
Variable body_price:mlstring ->option N.
Variable alloc_fee C:N.
Definition inspect f:=dive f||bool_decide(f=strlit "modify_state_commit") ||bool_decide(f=strlit "set_account") ||bool_decide(f=strlit "destroy_account").
Definition journal_fee:N:=5100000000000.
Definition Ymt6 a d e:=a-C*(d-N.min d e).
Definition zero_bytes p:=option_map(fun n=>(n,0)) (quote p).
Definition copy_bytes p:=match flat p,retained 40 p with Some n,Some d=>Some(n,d)|_,_=>None end.
Definition binding_fee f args:=if bool_decide(f=strlit "alloc")then Some(alloc_fee,Yl4J args)else option_map(fun n=>(n,0)) (body_price f).
Fixpoint earned fuel(p:prog 64):option(N*N):=match fuel with O=>None|S fuel=>match p with|Seq x y=>if linear x then match earned fuel x,earned fuel y with Some(a,d),Some(b,e)=>Some(1+(a+b),d+e)|_,_=>None end else zero_bytes p|If g x y=>match earned fuel x,earned fuel y with Some(a,d),Some(b,e)=>Some(YA p+N.max(Ymt6 a d e) (Ymt6 b e d),N.min d e)|_,_=>None end|DecCall key sh f args q=>match binding_fee f args,earned fuel q with Some(a,d),Some(b,e)=>Some(YA p+(a+b),d+e)|_,_=>None end|panLang.Call(Some(None,None))f args=>if bool_decide(f=strlit "jset")then Some(YA p+journal_fee,19)else if inspect f then match coded f with Some b=>option_map(fun x=>(YA p+fst x,snd x))(earned fuel b)|None=>None end else zero_bytes p|panLang.Call(Some(Some _,None))f args=>if dive f then copy_bytes p else zero_bytes p|_=>zero_bytes p end end.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Q:forall p a,quote p=Some a ->Ybt C root start p a.
Hypothesis Flat:forall p a,flat p=Some a ->YbZ root start p a.
Hypothesis Body:forall f a,body_price f=Some a ->forall ps b rt,FLOOKUP Yi f=Some(ps,(b,rt)) ->Ybt C root start b a.
Hypothesis Alloc:forall ps b rt,FLOOKUP Yi(strlit "alloc")=Some(ps,(b,rt)) ->YbZ root start b alloc_fee.
Lemma bound_entry f args a d:binding_fee f args=Some(a,d) ->YmjC C root start f args a d.
Proof.
unfold binding_fee;destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;subst;intros[= <- <-];apply YmjH;exact Alloc.
- destruct(body_price f)eqn:K;intros[= <- <-];apply named;intros;apply uncredited;eapply Body;eassumption.
Qed.
Hypothesis Journal:forall args,YmjC C root start(strlit "jset")args journal_fee 19.
Lemma recycle p a d e:earns C root start p a d ->earns C root start p(Ymt6 a d e)(N.min d e).
Proof.
intros P s R M H r t k E Settled W.
destruct(P s R M H r t k E Settled W)as[B K];split;[|exact K].
pose proof(N.mul_le_mono_l _ _ C(N.le_min_l d e));unfold Ymt6;rewrite N.mul_sub_distr_l;rewrite N.mul_add_distr_l in B|- *;lia.
Qed.
Lemma earned_ok fuel:forall p a d,earned fuel p=Some(a,d) ->earns C root start p a d.
Proof.
induction fuel as[|fuel IH];intros p a d E;[discriminate|].
assert(Z:zero_bytes p=Some(a,d) ->earns C root start p a d).
{ unfold zero_bytes;destruct(quote p)eqn:K;intros[= <- <-];apply uncredited;exact(Q _ _ K). }
destruct p;cbn[earned]in E;try exact(Z E).
- destruct(linear p1)eqn:L;[|exact(Z E)].
destruct(earned fuel p1)as[[x u]|]eqn:A;[|discriminate];destruct(earned fuel p2)as[[y v]|]eqn:B;[|discriminate];injection E as<- <-.
exact(YmjA _ _ _ _ _ _ _ _ _ L(IH _ _ _ A)(IH _ _ _ B)).
- destruct(earned fuel p1)as[[x u]|]eqn:A;[|discriminate];destruct(earned fuel p2)as[[y v]|]eqn:B;[|discriminate];injection E as<- <-.
pose proof(recycle _ _ _ v(IH _ _ _ A))as T1.
pose proof(recycle _ _ _ u(IH _ _ _ B))as T2.
rewrite(N.min_comm v u)in T2.
pose proof(YmjB _ _ _ e _ _ _ _ _ _ T1 T2)as Both.
rewrite N.min_id in Both;exact Both.
- destruct o as[[[dst|] [h|]]|];try exact(Z E).
+destruct(dive _)eqn:D;[|exact(Z E)]. unfold copy_bytes in E;destruct(flat _)eqn:G;[|discriminate];destruct(retained _ _)eqn:R;[|discriminate];injection E as<- <-.
exact(Ymj9 _ _ _ _ _ _(Flat _ _ G)(YmAI _ _ _ R)).
+destruct(bool_decide _)eqn:J.
{ apply bool_decide_spec in J;subst;injection E as<- <-;apply YmjD;apply Journal. }
destruct(inspect _)eqn:D;[|exact(Z E)].
destruct(coded _)as[b|]eqn:Db;[|discriminate].
destruct(earned fuel b)as[[x u]|]eqn:A;[|discriminate];injection E as<- <-;cbn[fst snd].
apply YmjD;apply named;intros ps body rt K;rewrite(Yl4I _ _ _ _ K)in Db;injection Db as ->;exact(IH _ _ _ A).
- destruct(binding_fee _ _)as[[x u]|]eqn:A;[|discriminate];destruct(earned fuel p)as[[y v]|]eqn:B;[|discriminate];injection E as<- <-.
exact(YmjG _ _ _ _ _ _ _ _ _ _ _ _(bound_entry _ _ _ _ A)(IH _ _ _ B)).
Qed.
End Calculator.
End Qeux.
Module Qeuy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qv7 Qag Qcu Qap QbJO QyN QY QJ QG QcK QbFD QN QT QbFE Qac Qaw QF4 QaF2 QCr Q4J Q17 QbP1 Qch Q0u Q6p QaH.
Import finite_map alist.
Import asm.
Import HostMemory.
Import Qat Qa9 QaQ QaM QY QJ Qab Qac QvP Qh5.
Import words alignment.
Import lemmas.
Import extra.
Import SourceSemantics.
Import Qsj QlT Qyj Qaw QFF Qag QSB QvG QbL QaI QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QaM QcJ QJ Qab Qaw Qac Qsj Q8z QJ3 QDo QvG QTO QeW.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qby QaQ QdO QaT Qat ProtectedGlobal Qaw QaM QFu QET Qh5 SiteTracker QbX Qag Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qej Qcy Qb6 QbL QTO QdOt QdOu Qenj Qenk Qenq Qens QbdR QSf Qas QT Qap QJ QN QbdT Qac QY Qab QCO QbdS QG QaI QbSV QbF.
Import QbSU ReachKey Q1c.
Import Parameters.
Import QYI Qll QZP Q0V.
Import QZO QYe QXG Q0b QO0 Qhl Qbr QaT Q0Q QR6 QEF Qra QSr QL7 Qa7 QkF Qat QHf QT QbF Qbu Qac Qab QX7 QlZ Q09 QY Qas Qag Qap QJ QyE QoQ QN QG Q1i QXf QTK Q1o Q1n Q1m QyF.
Import QLQ QaM SiteTracker Qsz Qdl.
Import SourceSemantics.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import SourceSemantics.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE QkQ.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QbL QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp Qac QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qag Qch Qcu Qil QiK QnN QmD Qn2 QbF QaH Qac Qbr QmV QjF Qna QY Qng Qaw.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qrn Qrt Qrk Qqg QtX Qb6 QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QcR Qej Qcy Qu0 Quv QuO.
Import IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QtI QyF QAO QxZ QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QE6 QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qag Qch Qil QiK QnN QmD Qn2 QbF QaH Qac Qbr QmV QjF Qna QY Qng Qaw.
Import BBPc BBJump BBSwap BBCopy Qee QbL Qj5.
Import Qrn Qrt Qrk Qqg QtX Qb6 QsG QeW Qmz QcK QkQ Qcl Qcn QcR Qej Qcy.
Import Qu0 Quv QuO IRBackCapBuilderShift.
Import QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qcu Qkm.
Import QAM QxZ QlM Qsz Quo.
Import ListNotations.
Import QiA Qcg Qhf QAM Qsz.
Import Qenj Qens QbQp QcT3 QbP1 Q6p QbJO QnC.
Import IRBackCapBuilderShift Qcl Qcn QcR Qej.
Import QcTA QaF2 QcT3 QCr Qcu QuO.
Import panSem panProps.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation deleg:=(Yh guestFn_set_delegation).
Import QbJP.
Local Abbreviation jb:=(Yh guestFn_jset).
Theorem Ymt7:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall s u,reached QG.entry_call(set_clock k s0)deleg s ->reached deleg s jb u ->Yfj9 u).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)E s u Rs Ru.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
set(start:=set_clock k s0)in*.
destruct(Yfa start M Bs(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(Ymj5 start s(proj1 M)Rs)as(depth&Rd&Tail).
destruct(Yg3r start depth(proj1 M)Rd)as(prep&Rp&Rpd&Same).
pose proof(late_everywhere 3 s0 k E)as Late.
assert(Ts:3<=clock depth)by exact(late_start _ _ _(Late _ depth Rd)).
pose proof(Yas _ _ _ _ Rpd)as Tp.
assert(Ck:clock depth<=k)by(pose proof(Yas _ _ _ _ Rd)as X;exact X).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((_& (_&_&Rest&_) &_) &_&Auth&_).
destruct(proj2 Meter(0+1)U1 P1)as((_&Facts1) &_).
assert(Clk:0+1<=clock start)by(change(0+1<=k);lia).
destruct(Facts1 Clk)as((Seeds1& (_&_&Rest1&_) &_) &_).
destruct(Runs(0+1)Clk U1 P1)as(Txs1&_).
pose proof(Yvd input ctxt s0 k(0+1+1)D U1 P1 Seeds1)as Systems1.
destruct(Ymib input ctxt s0 k depth(0+1)D U1 P1(Ymiu input ctxt s0 k(0+1)D U1 P1 Rest) (fun x msg Rx Tx Nx=>Ymic input ctxt s0 k(0+1+1)D U1 P1 Systems1 Txs1 Rest1 x msg Rx Tx Nx)Rd ltac:(lia))as(ev&msg&te&Active&Frame&Cm&Cases).
pose proof(path_mapped _ _ _ _ M Rd)as Md.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Md);apply(Qbr.Ycr depth ev _ Md Frame);[lia|reflexivity|lia|reflexivity]).
destruct(YfAW depth s ev msg Md Active Cells Cm Tail)as(te' &count&Te&Count&Pos).
destruct Cases as[(_&_&Ct&Zero)|((Sized&_&Ct&_) &_)].
{ exfalso;rewrite Ct in Te;injection Te as<-;rewrite Zero in Count;injection Count as<-;exact(Pos eq_refl). }
assert(Low:scratchStart<=w2n ev)by exact(proj1 Frame).
assert(Raw:YiPJ depth).
{ refine(proj1 Auth prep depth Rp(N.le_0_l _)Rpd Same _).
pose proof(Late _ prep Rp)as X;destruct(evaluate(preparation,prep))as[r9 t9]eqn:Run9;pose proof(X r9 t9 Run9)as Y;cbn[snd];lia. }
destruct(Raw ev msg te' count Active Low(proj1 Cells)Cm Sized Te Count Pos s Tail)as(Recipient&Inputs).
assert(Dom:memaddrs depth(ev+n2w 112)%w)by(rewrite(proj2 Md);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg06 depth s ev msg Md Active Dom Cm Tail Recipient)as Seed.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ depth _ _(proj1 Md)depth_keeps_active Tail))Active)as Active1.
pose proof(YiPq start depth 0 M Bs U0 P0 Rd(N.le_0_l _))as Arena.
pose proof(YiPG input ctxt s0 k s ev D Rs Active1 Low(proj1 Cells) (fun v V=>YbrG start depth v Yw0 M Bs Rd Arena(reached_trans _ _ _ _ _ _ Tail V)eq_refl)Seed Inputs)as Tables.
exact(proj1 Tables false u Ru).
Qed.
Theorem Ymt8:covered_starts(fun _ _ s0 k=>forall s u,reached QG.entry_call(set_clock k s0)deleg s ->reached deleg s jb u ->Yfj9 u).
Proof.
refine(YRr 3 _ _ Ymt7 _).
intros input ctxt s0 k Cm All s u Rs Ru.
destruct(All(raised 3 s)(raised 3 u)(Yvq 3 _ _ _ _ Rs)(Yvq 3 _ _ _ _ Ru))as(hp&log&r&A&B&C&E&G).
exists hp,log,r;split;[exact A|split;[exact B|split;[exact C|split;[|exact G]]]].
exact(QRV.Yv5(raised 3 u)u hp r eq_refl E).
Qed.
End Qeuy.
Module Qeuz.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Open Scope N_scope.
Import Qcz Qwb QJ.
Import QjS QlB QeC FrameIterationWork.
Import Qhf Qkw Qds Qfo Qcg.
Import words.
Import QEz QF2 Q9F.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qeh6.
Local Opaque grow YhY YbL known Yel.
Import QI1.
Import ListNotations.
Import Qcg QjS Qeng Qenh Qenu.
  Local Opaque Qeo3.capped_rate.
Import Qeo8 QbJP QTD.
Local Abbreviation jb:=(Yh guestFn_jset).
Local Abbreviation db:=(Yh guestFn_set_delegation).
Definition jf:=walk 12(known(YbL extras)sharp_rows)Yea[Qeur.ready_row]200[]jb.
Definition price:N:=Eval vm_compute in match jf with Some n=>n|None=>0 end.
Print price.
Lemma Ymt9:jf=Some price.
Proof. vm_cast_no_check(eq_refl(Some price)). Qed.
Lemma YmtA:price<=5100000000000.
Proof. vm_compute;discriminate. Qed.
Lemma jbody:body_of(FLOOKUP Yi(strlit "jset"))=jb.
Proof. vm_compute;reflexivity. Qed.
Local Opaque price.
Theorem YmtB {F} (s:state 64 F):mapped s ->QiA.alive(fst(evaluate(db,s)))=true ->List.Forall(YaW db s)extras -> (forall u,reached db s(Yh guestFn_htab_set)u ->set_ok u) -> (forall u,reached db s jb u ->Yfj9 u) ->forall args,Qenv.YmjC 475000000000 db s(strlit "jset")args 5100000000000 19.
Proof.
intros M A Ge Ready Layout args z body ls rt t v j Mz H(vs&Args&L&K)R B J.
unfold lookup_code in L;rewrite(proj1 Mz)in L;destruct(FLOOKUP Yi(strlit "jset"))as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
assert(E:b0=jb)by exact(eq_trans(f_equal body_of(eq_sym D))jbody);subst b0.
set(e:=set_locals ls(dec_clock z))in*.
pose proof(journal_credit db s e t v M R H(Layout e R)B)as Drop.
assert(Rs:List.Forall(Yb2 12 db s)[Qeur.ready_row]).
{ constructor;[exact(Qeur.Ymsy 12 s ltac:(vm_compute;discriminate)(proj1 M)A Ready)|constructor]. }
pose proof Ymt9 as P.
destruct(Qhf.walk_ok 12 _ Yea _ _ _(Yhp _ _ _ Ge) (YiE _ _)Rs 200%nat jb[]price e P R Mz H(QeC.knows_none _ e)_ _ _ B ltac:(discriminate)J)as[U V].
change(j+12*room t<=price+12*room z)in U;change(room t+20<=room z)in Drop.
split;[pose proof YmtA;lia|exact(V eq_refl)].
Qed.
End Qeuz.
Module Qev0.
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
Import QG Qgr Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM QY.
Open Scope N_scope.
Import QJ QY Qzy.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qds Qfo Qcg.
Import words.
Import QEz QF2 Qcl Qcn QrU Q9F.
Local Opaque evaluate Yi guestAst evaluate_decls YhY YbL walk.
Import QpU Qeh6.
Local Opaque grow YhY YbL known Yel.
Import QI1 QdXG Qeh8.
Import ListNotations.
Import Qcg Qjq QrL QdUH QdpS QdYU QdpR Qxm QjS Qene Qeng Qenh Qent Qenu.
Import Qeuw.
  Local Opaque Qeo3.capped_rate.
Definition full:=Eval vm_compute in match auth_walk commits with Some n=>n|None=>0 end.
Definition stride:=Eval vm_compute in match auth_walk advance with Some n=>n|None=>0 end.
Definition skip_cost:=Eval vm_compute in match auth_walk panLang.Skip with Some n=>n|None=>0 end.
Definition guard:=QdXG.first_part closing.
Definition fallback_price(w:prog 64 ->option N) (pr:mlstring->option N)f b:=match w b with Some n=>Some n|None=>if floor_ok b then pr f else None end.
Lemma fallback_sound {F} (start:state 64 F)root C w pr: (forall p n,w p=Some n ->Ybt C root start p n) ->Yhi root start pr ->forall f ps b rt a,FLOOKUP Yi f=Some(ps,(b,rt)) ->fallback_price w pr f b=Some a ->Ybt C root start b a.
Proof.
intros P Env f ps b rt a L U;unfold fallback_price in U.
destruct(w b)eqn:Wb.
- injection U as<-;exact(P _ _ Wb).
- destruct(floor_ok b)eqn:Fb;[exact(Yri C root start b a Fb(Env f ps b rt a L U))|discriminate].
Qed.
Definition callee f:=if bool_decide(f=strlit "get_code")then Some Qeuu.code_paid else match FLOOKUP Yi f with Some(_,(b,_))=>fallback_price auth_walk(YaI YP7)f b|None=>None end.
Definition work_bytes:=Qeux.earned auth_walk(QDY.Yrk YP7)callee 84 auth_byte 60%nat commits.
Definition earned_cost:=Eval vm_compute in match work_bytes with Some(n,_)=>n|None=>0 end.
Print earned_cost.
Definition per_commit:=Eval vm_compute in earned_cost-auth_byte*182.
Lemma bytes_checked:Qeux.earned auth_walk(QDY.Yrk YP7)callee 84 auth_byte 60%nat commits=Some(earned_cost,182).
Proof. vm_cast_no_check(eq_refl(Some(earned_cost,182))). Qed.
Definition closing_bound:=Eval vm_compute in 1+((YA guard+N.max per_commit skip_cost)+stride).
Print full. Print per_commit. Print closing_bound.
Lemma commit_walk:auth_walk commits=Some full.
Proof. vm_cast_no_check(eq_refl(Some full)). Qed.
Lemma advance_walk:auth_walk advance=Some stride.
Proof. vm_cast_no_check(eq_refl(Some stride)). Qed.
Lemma skip_walk:auth_walk panLang.Skip=Some skip_cost.
Proof. vm_cast_no_check(eq_refl(Some skip_cost)). Qed.
Definition capped_flat:N:=Eval vm_compute in match Qeo3.capped_rate(Some closing_bound)full auth_walk auth_byte YP7 YmiN with Some n=>n|None=>0 end.
Print capped_flat.
Lemma capped_checked:YdF(Qeo3.capped_rate(Some closing_bound)full auth_walk auth_byte YP7 YmiN)capped_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque fallback_price YaI YP7 Qeux.earned Qenv.earns QDY.Yrk.
Definition YmtC:N:=capped_flat.
Lemma YmtD:(capped_flat<=?YmtC)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem completed_delegation_price:Ykgy ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)s ->mapped s ->has_heap s ->QiA.Ycl auth_byte s(Yh guestFn_set_delegation)YmtC).
Proof.
pose proof capped_checked as Q;intro O;refine(Ya8 _ _ _(Yab _ _ Ymj8(Yab _ _ O(Yab _ _ Yl4O(Yab _ _ YmiM(Yab _ _ Qeup.Ymsx Qeuy.Ymt8))))));intros input ctxt s0 k(Count&G&Clear&Empty&Ready&Jlayout)s At Ms0 Hs0 r0 t0 k0 E0 Nt0 W0 A0.
assert(Al:QiA.alive(fst(evaluate(Yh guestFn_set_delegation,s)))=true)by(rewrite E0;exact A0).
assert(P0:YdR auth_byte s(Yh guestFn_set_delegation)capped_flat).
2:{ destruct(P0 r0 t0 k0 E0 Nt0 W0)as[X Y];unfold owed in X;rewrite(QiA.YkZ3 _ A0)in X,Y;pose proof(proj1(N.leb_le _ _)YmtD);split;[lia|exact(Y eq_refl)]. }
revert Ms0 Hs0;clear E0 Nt0 W0 A0;intros Ms0 Hs0.
assert(Gm:List.Forall(YaW(Yh guestFn_set_delegation)s)Yj0).
{ constructor;[refine(YdK _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
assert(Ge:List.Forall(YaW(Yh guestFn_set_delegation)s)extras).
{ unfold extras;apply List.Forall_app;split;[exact Gm|].
constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
assert(Env:Yhi(Yh guestFn_set_delegation)s(YaI YP7)).
{ refine(QjS.put_given _ _ _(strlit "recover_authority",YlAy) (YkeB _ _ _(YDH(Yh guestFn_set_delegation)s Yj0 Gm))_).
refine(YdK _ _ "recover_authority" _ _ _(Ydr _ _ _ _(Ylaj _)));vm_compute;reflexivity. }
assert(Rb:List.Forall(Yb2 auth_byte(Yh guestFn_set_delegation)s)base_rates).
{ rewrite<- base_rates_ok;unfold base_plan;apply Yla;[exact(Yhp _ _ _ Ge)|apply YiE|].
constructor.
{ intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "htab_get"))=Yh guestFn_htab_get)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_htab_get)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yri auth_byte _ _(Yh guestFn_htab_get)_ ltac:(vm_compute;reflexivity)(Ydr _ _ _ _(Qdm4.YlVp _))sx Re M H). }
constructor.
{ intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "destroy_storage"))=Yh guestFn_destroy_storage)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_destroy_storage)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Yri auth_byte _ _(Yh guestFn_destroy_storage)_ ltac:(vm_compute;reflexivity)(Empty s At)sx Re M H). }
constructor.
- exact(Qeur.Ymsy auth_byte s ltac:(vm_compute;discriminate)(proj1 Ms0)Al(fun u Ru=>Ready s u At Ru)).
- constructor;[|constructor;[exact(Qeuq.cheap_row_paid s(proj1 Ms0)Al)|constructor;[exact(Qeuv.Ymt5 s(proj1 Ms0)Al)|constructor]]].
intros ps body sh D sx vs Re M H _ _ _.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:body=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym D))Fn). subst body.
exact(Qeuu.Ymt1 s Ms0 Al Ge(fun u Ru=>Ready s u At Ru)sx Re M H). }
assert(Bw:forall p n,base_walk p=Some n ->Ybt auth_byte(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold base_walk in W;exact(Qhf.walk_ok auth_byte _ Yea _ _ _(Yhp _ _ _ Ge) (YiE _ _)Rb 200%nat p[]n z W Re M H(QeC.knows_none _ z)). }
assert(Rs:List.Forall(Yb2 auth_byte(Yh guestFn_set_delegation)s)auth_rates).
{ constructor;[|constructor;[|exact Rb]];intros ps body sh D sx vs Re M H _ _ _;cbn[fst snd]in*.
- assert(E:body=Yh guestFn_set_code)by exact(eq_trans(f_equal body_of(eq_sym D))code_code);subst body.
exact(QedQ.Yltw auth_byte _ _ _ _(fun ps0 b0 rt0 D0=>Env _ _ _ _ _ D0 alloc_checked)(Bw _ _ tail_checked)sx Re M H).
- assert(E:body=Yh guestFn_increment_nonce)by exact(eq_trans(f_equal body_of(eq_sym D))nonce_code);subst body.
refine(QedQ.Yltx auth_byte _ _ account_price _ _ _(QDY.YTh _ _ _ Env _ _ copy_checked)(Bw _ _ nonce_checked)sx Re M H).
intros ps0 b0 rt0 D0;assert(E0:b0=Yh guestFn_get_account)by exact(eq_trans(f_equal body_of(eq_sym D0))account_code);subst b0;exact(Bw _ _ account_checked). }
assert(Walk:forall p n,auth_walk p=Some n ->Ybt auth_byte(Yh guestFn_set_delegation)s p n).
{ intros p n W z Re M H;unfold auth_walk in W;exact(Qhf.walk_ok auth_byte _ Yea _ _ _(Yhp _ _ _ Ge) (YiE _ _)Rs 200%nat p[]n z W Re M H(QeC.knows_none _ z)). }
refine(Qeo3.capped_rate_ok(Some closing_bound)full auth_walk(Yh guestFn_set_delegation)s auth_byte YP7 YmiN _ Env Walk _ _(YdT _ _ Q)s(reached_root _ _)Ms0 Hs0).
- intros b[= <-];destruct YblT as(_&_&_&_&S5);rewrite S5.
refine(Qeo1.paid_seq auth_byte full _ _ _ _(YA guard+N.max per_commit skip_cost)stride _(Qeo1.plain _ _ _ _ _ _(Walk _ _ advance_walk))).
refine(Qeo1.paid_if auth_byte full _ _ _ _ _ per_commit skip_cost _(Qeo1.plain _ _ _ _ _ _(Walk _ _ skip_walk))).
refine(Qeny.settle_price auth_byte _ _ commits earned_cost 182 full _(Walk _ _ commit_walk)).
refine(Qeux.earned_ok auth_walk(QDY.Yrk YP7)callee 84 auth_byte _ _ Walk _ _ _ _ 60%nat commits earned_cost 182 bytes_checked).
+intros p n W;exact(QDY.YTh _ _ _ Env _ _ W).
+intros f a U ps bdy rt L;unfold callee in U;destruct(bool_decide _)eqn:D.
*apply bool_decide_spec in D;subst f;injection U as<-.
assert(Fn:body_of(FLOOKUP Yi(strlit "get_code"))=Yh guestFn_get_code)by(vm_compute;reflexivity).
assert(E:bdy=Yh guestFn_get_code)by exact(eq_trans(f_equal body_of(eq_sym L))Fn). subst bdy.
exact(Qeuu.Ymt1 s Ms0 Al Ge(fun u Ru=>Ready s u At Ru)).
*rewrite L in U;exact(fallback_sound _ _ auth_byte auth_walk(YaI YP7)Walk Env f ps bdy rt a L U).
+intros ps body rt D;exact(Env _ _ _ _ _ D alloc_checked).
+exact(Qeuz.YmtB s Ms0 Al Ge(fun u Ru=>Ready s u At Ru) (fun u Ru=>Jlayout s u At Ru)).
- intros z w Rz Rd;exact(Count z w(reached_trans _ _ _ _ _ _ At Rz)Rd).
Qed.
End Qev0.
Module Qev1.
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
Import QG QT QQ QJ QrL Qcl Qcn Qcg Qev0.
Open Scope N_scope.
Definition capped_flat:=Qev0.capped_flat.
Theorem completed_delegation_price:Ykgy ->covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)s ->mapped s ->has_heap s ->QiA.Ycl 485000000000 s(Yh guestFn_set_delegation)YmtC).
Proof.
intro O;refine(Ya8 _ _ _(Qev0.completed_delegation_price O)).
intros input ctxt s0 k P s At M H r t w E Nt W A.
destruct(P s At M H r t w E Nt W A)as[X Y].
pose proof(proj1(YdS(Yh guestFn_set_delegation)s t r ltac:(vm_compute;reflexivity)M H E(QiA.YkZ3 r A)))as B.
split;[change 485000000000 with(475000000000+10000000000);unfold Qeuw.auth_byte in X;nia|exact Y].
Qed.
End Qev1.
Module Qev2.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qak Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QQ QdH QFO QAv QfW QyS Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QY QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn QcR Qej Qa2 Qdx Qcg QsJ.
Import QsJ.
Open Scope N_scope.
Import ListNotations.
Import Qnv QGP QKa QeW Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QIV QdUX QeaX Qdxb Qefd.
Import Qefk QbY Qa5.
Theorem live_frames_last five rate cheap dear deposit last terminal paired middle kill opening high made clean:cheap*3<=dear*2 ->five<=dear*5 ->paired+deposit<=dear*44998 ->Qegn.poor_round_fee<=cheap ->N.max middle(N.max cheap opening+deposit)<=dear*98 ->high<=dear*98 ->made<=dear*10998 ->made+deposit<=dear*11000 ->clean+last<=deposit ->opening<=middle ->kill<=dear*4998 ->covered_starts(fun _ _ s0 k=>Qegz.focused_split QG.entry_call(set_clock k s0)rate paired kill opening) ->covered_starts(fun _ _ s0 k=>QejA.read_split QG.entry_call(set_clock k s0)rate middle) ->covered_starts(fun _ _ s0 k=>Qej9.poor_split QG.entry_call(set_clock k s0)rate Qegn.poor_round_fee) ->covered_starts(fun _ _ s0 k=>Qegn.poor_split QG.entry_call(set_clock k s0)rate Qegn.poor_round_fee) ->covered_starts(fun _ _ s0 k=>Qego.YlzL QG.entry_call(set_clock k s0)rate Qegn.poor_round_fee) ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Qegy.YO8 5 Qegy.self_codes QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 30 Qegy.Ylzo QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 3 Qegy.Ylzn QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 2 Qegy.Ylzp QG.entry_call start rate Qegn.poor_round_fee) ->cleanup_bound rate clean ->139+Qegs.create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>Qefd.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qefd.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qefd.hash_split QG.entry_call(set_clock k s0)rate cheap) ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR rate s YR terminal) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Qak.Yae sys ->QedI.Yltb Qak.Yae sys rate high) ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Qak.Yae sys ->Qefd.whole_split Qak.Yae sys rate made) ->covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row Yae sys ->Ybt rate Yae sys(Yh guestFn_run_frames) (YlmK terminal Yz9(dear*(Yz9+98)+last))).
Proof.
intros Q1 Q2 Qp Q4 Q5 Q6 Q7 Q7b Q8 Q9 Q10 Med Read Light Few Thin Tiny Cl Cc Old Hash Split Dear Done Create.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5(Yab _ _(Yab _ _ Split(Yab _ _ Hash Old)) (Yab _ _(Yab _ _(Yab _ _ Med(Yab _ _ Read Light)) (Yab _ _ Few(Yab _ _ Thin Tiny)))Cl)))(Yab _ _(Yab _ _(Yab _ _ Dear(Yab _ _ Done Create))Yl1U) (Yab _ _ Ycn(Ykev _ 3(Yab _ _ Ycn Yei)))))).
intros input ctxt s0 k((D& (Rounds&HashRows&OldRows) & ((Medium&Rs&Ls) &Spare&Scant&Shorts) &Clean) & ((Row&Fin&Make) &Fund) &Facts&Late&Meter&_)row fin sys Root Run0 Site.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Top.
unfold start_setup in D;unfold Yef in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(Map0&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykeu input ctxt s0(k+3)D Meter Checked)as Prem.
assert(OnRow:Ybt rate Yae sys YR terminal).
{ intros a R Ma Ha.
destruct(Yly4 row fin a(eq_trans(YlT _ _ _ _ Root)(proj1 Map0))Run0(reached_trans _ _ _ _ _ _ Site R))as(y&Y).
exact(Row a y(reached_trans _ _ _ _ _ _ Top R)Y Ma Ha). }
refine(YlmL _ _(money dear deposit last)terminal rate _ _ OnRow _ _ _ _).
- intros s t n R;exact(Pay s t n(reached_trans _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QejA.YmAB input ctxt s0 k sys rate cheap five paired middle kill opening high made clean dear deposit last D Top Prem Pay Q1 Q2 Qp Q4 Q5 Q6 Q7 Q7b Q8 Rounds HashRows OldRows Cc Q9 Q10 Medium Rs Ls Spare Scant Shorts _ _ _ s u n p j R).
+intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+exact(Fin sys Top).
+exact(Make sys Top).
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
pose proof(YHY h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite<-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(Yz9+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End Qev2.
Module Qev3.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qak Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 Qjq Qdx Qcz Qcg Qoq.
Open Scope N_scope.
Import ListNotations.
Import QrL Qsp QFv QGP QKa QeW Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QsT QKA QFL Qdxb.
Import QbY.
Definition small_round:=Eval vm_compute in N.max QelU.Ymbi((Qeff.span_price+2)/3).
  Local Abbreviation margin:=Qemq.margin.
Local Abbreviation YmhG:=Qemr.YmhG.
Definition last_round:N:=0.
Definition frame_deposit:=Eval vm_compute in Qemp.Ymgx+52+margin+last_round.
Definition read_fee:=Eval vm_compute in N.max Qen1.short_price QenF.YmiH.
Definition paired_fee:=Eval vm_compute in(QenV.pair_bound+frame_deposit+margin+44997)/44998.
Definition unit_fee:=Eval vm_compute in N.max paired_fee(N.max(N.max((QenF.YmiG+margin+4997)/4998) (N.max(N.max(small_round+margin) ((QelU.blob_price+margin+1)/2)) ((QelT.Ymbg+margin+4)/5))) (N.max((N.max read_fee(N.max small_round QenF.YmiH+frame_deposit)+margin+97)/98) (N.max((QedI.Ylta+margin+97)/98) ((Qel4.whole_price+frame_deposit+margin+10997)/10998)))).
Lemma expanded:YkR Yfd ->covered_starts(fun _ _ s0 k=>QelU.Ymbm QG.entry_call(set_clock k s0)lean_rate small_round QelU.blob_price).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _(Qefj.Yly0 G) (Yab _ _(QelU.dry_rounds G) (QelU.Ymbn G)))).
intros input ctxt s0 k(Rows&Quick&Blob);split;[|exact Blob];split.
2:{ assert(Q:QelU.Ymbi<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:Qeff.span_price<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Definition joint_frames_total:=Eval vm_compute in YlmK QelS.Ymbd Yz9(unit_fee*(Yz9+98)+last_round+YmhG).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row Yae sys ->Ybt lean_rate Yae sys(Yh guestFn_run_frames)joint_frames_total).
Lemma read_hold:Qdlz.first_heads_code ->YkR Yfd ->covered_starts(fun _ _ s0 k=>QejA.read_split QG.entry_call(set_clock k s0)lean_rate read_fee).
Proof.
intros First G;refine(Ya8 _ _ _(Qen8.short_price_given First YwR G)).
assert(Le:Qen1.short_price<=read_fee)by(vm_compute;discriminate).
intros input ctxt s0 k R s t j b i At M H Run W NC Nd Tags Op.
exact(N.le_trans _ _ _(R s t j b i At M H Run W NC Nd Tags Op) (proj1(N.add_le_mono_r _ _ _)Le)).
Qed.
Theorem joint_frames:Qdlz.first_heads_code ->YkR Yfd ->joint_frames_paid.
Proof.
intros First G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall row fin sys,reached QG.entry_call(set_clock k s0)YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row Yae sys ->Ybt lean_rate Yae sys(Yh guestFn_run_frames) (YlmK QelS.Ymbd Yz9(unit_fee*(Yz9+98)+last_round+YmhG)))).
refine(Qemr.live_frames_kept QelT.Ymbg lean_rate small_round QelU.blob_price unit_fee frame_deposit last_round QelS.Ymbd QenV.pair_bound read_fee QenF.YmiG QenF.YmiH QedI.Ylta Qel4.whole_price Qemp.Ymgx _ _ _ _ _ _ _ _ _ _ _ _(QenV.lower_split_given First YwR G) (read_hold First G) (QenX.poor_split_rounds YwR G) (Qegn.poor_split_rounds YwR G) (Qego.YlzM YwR G) (Qegy.Ylzw YwR G) (Qemp.Ymh9 QemY.Ymg7 QemY.Ymg8 YwR G(QemY.YmgD lean_rate))_(QelT.selfish G) (QelT.hashed G) (expanded G) (QelS.Ymbf First YwR G) (QedI.Ylte YwR G) (Qel4.YmaH YwR G));vm_compute;try discriminate.
all:match goal with|- ?g=>idtac g end.
Qed.
  Theorem joint_frames_hold:Qdlz.first_heads_code ->YjL YFC YE1 ->YK2 ->joint_frames_paid.
Proof. intros First A C;exact(joint_frames First(YkhR(Ykgz YR _ _ A)C)). Qed.
Print unit_fee.
End Qev3.
Module Qev4.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay Qa7 Qum Qbc QbM Qab.
Import Qds Qfo Qcg QEz QF2 QdjX QpU Qdjc.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ Qbc FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import QGP QeW Qff QKA QdjX.
Import Qdjc QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl Qdjm.
Import Qay QbM Qbc QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QjS Qfl QQ Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk op_rows op_loops Yel YfW grow.
  Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy pre_new).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Let skip:=[84;85;240;245].
Lemma mid_alive(s:state 64 F)a:List.In a paid_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ mid_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(YkZe _ _ _ _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start) (paid_hold root start Given Pre Hot) (mid_hold root start Given Pre Hot)200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
End Round.
End Qev4.
Module Qev5.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM Qca.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM Qdjv QJe.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM Qca.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7.
  Definition reader_names:list mlstring:=List.map fst reader_codes.
Definition reader_plan:=Eval vm_compute in List.app call_plan(List.map(fun f=>(f,[]:list rng))reader_names).
Definition reader_table T X P:=fold_live lean_rate T X P 200 reader_plan((gao,([top],slab_account_fee))::read_rows T X P).
Definition reader_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=reader_table T X P in List.map(fun f=>(f,([],plain_fee R f)))reader_names).
Print reader_rows.
Lemma reader_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=reader_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))reader_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row R(fst a) (snd(snd a))))reader_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma reader_table_hold:slab_reads root start ->List.Forall(Ybs lean_rate root start) (reader_table T op_loops P).
Proof.
intro Rd;unfold reader_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem reader_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) -> (forall f,List.In f reader_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) ->List.Forall(Ybs lean_rate root start)reader_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)reader_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(Yc8 f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(YaW body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate body s(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM QdYL.witness_rate body s(Qff.Ybh Qdhu.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
exact(proj1(List.Forall_forall _ _)(reader_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Definition open_rows:list YbJ:=List.app reader_rows slab_rows.
End Qev5.
Module Qev6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl Qb1 QdM Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL Qc5 QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QT Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qft Qb2 Qg7 QbQ Qc5 QyF QAO QxZ QPL Qav QlM QgD Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qnc Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Qlk Q0m Quw QkC QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ QhE QbQ QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QrH QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf QU QX7 QlZ Q09 Qfb Qaz.
Import QoQ QWb QSf Qa7 QfZ QaG Qah QYI Qll QZX Qnu QZP QIF Qb1 Qap QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qft QbD QaE Qpf Qql QQ QbF Qbu Qac QUq Qai QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QgD QYH QXF QSU Qdl QlS QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QbQ QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QfZ QD9 QDQ QkC Qbk Qft Qpf QFd QrH QyE QEI Qnc Qlk Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE QU Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QT Qil QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc Qas.
Import QdM FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QuF Qkm QuX.
Import QAM QxZ QRW QlM QgD Quo Qav QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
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
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI Qnc Qbb Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qbk Qft QcWC QyE Qsv Qlk Qad Q0m Quw QkC QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ QfZ Qyi QEF QHf QU Q8V Qfp Qpf QbR Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno Qb1 Qa3 Qap QaG QaE Qbp QaP QaH Qac Qaj Qqv Qll QrK QrJ QrB QrO QhK QgQ QY Qi4 QT QuQ QrQ QfL.
Import Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbD Qah QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import Qy3 Qql QcOa Qzi Q0f Qaz Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ QhE.
Import QbQ QdMl QdN8 QdNS QdNT Qc5 QTK QkF QDQ Qkm QjJ Qe0 QrH QuF QtI QyF QLQ QAO Qav QlM QgD Q76 Qsz Quo QKE QEm Qdk1 Qdk2 Qdjz.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:YfQ).
Theorem placed_seen input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya1 start ws ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->placed_at ws bs u ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(Place2&_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem paid_slab {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YzJ s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybn g) ->sees_slab(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YHh cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlIS f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Yh9 read_mark(in_list YlIS)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ pose proof(small_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c caller f args D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena Lay Links W1 W2 Targ Lk Small L Here)as Lc.
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))as Rc.
exact(small_body f caller args b ls rt(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))Small(pinned_slab cacheTag input ctxt s0 k s caller _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Rc Work Seed Lc)Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yj h1=Yj s ->evaluate(before_mark Yb8(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:YZ h1)by(unfold YZ,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(YeG s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(YZA s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(YklF input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Ykkn cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YklG input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbH _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(YeG pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(placed_seen input ctxt s0 k s t _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site(reached_trans _ _ _ _ _ _ Hit To)Work Seed _).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold YZ,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qev6.
Module Qev7.
Import byte.
Import QE4 Qll QDe QpG Qqv QpI Qdx QkF QiM Qat QAL Qwz QiK Qby Qra QGk QGl QDs Qas Qil QbQ QaE QbR QGL Qy3 QlZ QIC QID QIz QIK Qfb QD3 QFj QH8 QcK Qxd QCp.
Import SiteTracker QoQ Qsv Qzv QCi.
Import Qar QuF QJu Qf1 QhE QJo.
Import Qt9 QaM MessageFields Qa7.
Import asm.
Import Classical.
Import HostMemory.
Import QFf Qyi QIU QFY QyV Qdl QHw QC1 QHr QJj Qbk Qah QbF Qac Qw7 Qai QJ Qab Qzi QY Qc5 QG Qbb.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa QJC Qlk Qkm QjJ Quk QB7 QzN QIw Qq8 QAM.
Import Quk QB7 QzN QIw Qq8 QAM QS4 QxZ QlM Q76 Qsz Quo Qdjz Qdk2 Qdk3 Qdk4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qt9.child_msg_site.
Lemma read_start_one {Seen:S->Prop}(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e YeQ(YhZ e) ->all_reads Seen YeQ(YhZ e)) ->all_reads Seen child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YrK _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(YapX e K))in Run;injection Run as<-.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybn g YeQ z ->generic_open g z m ev rec ->all_reads Seen YeQ z) ->all_reads Seen Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(Ybz _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YhZ e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YhZ e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YhZ e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YhZ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YJZ;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbD;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDq g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgMF;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymc g ->all_reads Seen Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:YfQ).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn g ->late_run lower Ybn g ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->YZ g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YcU cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycp bs tx msg fence first g sender ->Ycp bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbH _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgB g z _ _ _ _ _ sender Pass Sender)(YgB g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Qev7.
Module Qev8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QN QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qdjz Qdjx QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm Qdjz Qdk0 Qev6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem slab_paid_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=241 \/op=242) ->reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->sees_slab(Yh(Yax op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_slab(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Ykkl s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)_).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(Qev7.generic_paid_ready(item,(0,address))ws kb(YnF s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaK _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma slab_paid_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_slab f k.
Proof.
intros Op B;unfold opcode_slab,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(slab_paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem slab_call_covered:opcode_slab(strlit "op_call")241.
Proof. apply(slab_paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem slab_callcode_covered:opcode_slab(strlit "op_callcode")242.
Proof. apply(slab_paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End Qev8.
Module Qev9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG QcP Qno Qdl QbZ Qb1 Qap QbD Qbu QhV Qqv Qll QrK QrJ QrB QrO Qfb.
Import QuQ QrQ.
Import QfL QhE QkQ Qv9 QrG Qoo Qlp Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QaF FrameIterationWork Qa3 QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2 Qaz.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QaJ QnK Qoi QaE QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 Qbp QaP Qjv QbR QgZ.
Import QZ QT Qil Qaa QiK QnN QmD Qn2 QaV QbF QaH Qac QmV QjF Qna QY Qng Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qu0 QvX QuX.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc QcP.
Import Qdl QbZ Qas Qco QaF FrameIterationWork QbD QQ Qbu QhV Qai QJ Qab Qvk Qru QfI Qfb Qpn QN QG QdU Qar.
Import QkF Qat Qux QiM QtI Qb2 Qg7 QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import Qra Q18 Qbk QcWC Qsv QdU Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx QBV Qfp Qbo QtB Qfx.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QCm QWb QSf Qco Qa7 QcP QfZ QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Qsl QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V QWM Qlu QbZ Qas Qb2 QZ QT QaF Qaa Qcf QzY QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QrM QSr QAO QKE QyF Qli QcA.
Import byte.
Import QE4 QDe QpI Qdx Qbo QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QjJ QS4 QiZ QK4 QaM Qbl Qcf QgI Qra QfZ QD9 QDQ Qbk Qpf QFd QyE QEI Qbb Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno Qqv Qll QrK QrJ QrB QrO QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qaz QaE Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 Qbp QaP Qjv QgZ QZ QT Qil Qaa QiK QnN QmD Qn2 QaV QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ.
Import Qu0 QvX QvT IRBackCapBuilderShift.
Import QhE Qvc QcP QbZ Qas.
Import Qco FrameIterationWork QbD Qbu QhV.
Import Qab Qvk Qru QfI Qfb Qpn QdU Qar QkF Qat Qux QiM QtI QjM Qkm QuX.
Import QAM QxZ QRW QlM Quo QlI QAu QMw Qb1 QaF Qap Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk QbR Qcs5 QEm Qdgv Qdk0 Qdjx QJe QrM QcA QLQ QAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa QCm QbYy QEF QbcH QL7 QbYx QBV QZ QT Qco Qaa Qap Qcf Qbl QbD Qfp Qbo QtB Qql QQ QjM Qfx Qac Qaq QJ Qaj QN Qar.
Import Parameters.
Import SourceSemantics.
Import extra.
Import SourceSemantics Parameters.
Import alignment.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI Qbb QcWF QdNO.
Import QL7.
Import Qra Q18 Qbk QcWC Qsv Q0m Quw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf QBV Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF Q8V Qfp Qbo Q91 QcRM QcW2 Q1j QcW5 Q4P QpG Qno Qa3 Qbp QaP QaH Qqv QrK QrJ QrB QrO QhK QgQ Qi4.
Import QuQ QrQ QfL.
Import Qv9 Qvc.
Import FrameIterationWork QhV Qvk Qru QfI Qpn QdU.
Import Qy3 QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI.
Import Qhl QaT Q0Q QR6 QwK Qoa QHf QX7 QlZ Q09 Qfb Qaz.
Import QoQ QCm QWb QSf Qco Qa7 QcP QfZ QYI Qll QZX Qnu QZP Qqq QIF Qb1 Qap Qsl QbR Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V QWM Qlu QbZ Qas Qb2 QZ QT QaF Qaa Qcf QzY QbD QaE QaV Qpf Qql QQ QbF QjM Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QIk Qg7 Qar QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QrM QSr QAO QKE QyF Qli QcA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QT Qqq Qli Q0n QIF Qb1 QaF Qap Qcf QzY QaV Qpf Qql Qsl QQ QbF QjM Qai Qaq QJ Qab Qaj QcRs QcRt QlI QY QaJ QN QG QAu QIk Qg7 Qar.
Import SourceSemantics Parameters.
Import extra.
Import QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdR QbdT QbZ QSf Qas QbSV Qb2 QZ QT Qqq QcM8 Q0n QIF Qb1 QaF Qaa Qap Qcf QzY QbD QaE QcMS QaV Qpf QKi Qql QQ QbF QjM Qbu QbSU Qac Qai Qaq QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QlI QY QaJ QN QG QCO QAu QIk Qg7 Qar QkF QiM Qat.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Qra QcP.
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
Import alignment.
Import Parameters.
Import Qoa QCm QEF QL7 QZ QT Qb1 QaF Qaa Qap Qcf QbD QaE QaV Qfp Qbo Qql QQ QjM Qbu Qac Qai Qaq QJ Qab Qaj QlZ QcVx Qfb Qsv QlI QN QG QdU Qkh Qar Qa7 QkF QiM Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qap QzY QQ Qaq QJ QN QbdT Qac QY QjM Qab Qaj QcLW Qqq QCO QbdS Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi Qaa QcLZ QAu QlI QbSV QzY Qli QcLa Qql QaF QIk Qb1 Qar Qb2 Qg7 Qcf QbF.
Import QcM8 Qpf QIF QbSU Qsl ReachKey Q1c.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QfZ QYI Qll QZX Qnu QZP Q0V.
Import Qqq QIF Qsl Q0B Q0A QZO.
Import QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qco Qhl Qaj QaT Q0Q QR6 QEF Qra Qoa QCm QL7 Qb1 Qcf Qbo Qsv Qa7 QkF QiM Qat QHf QbZ Qb2 QT QaF QbD Qpf Qql QbF Qbu Qac Qai QbR Qab QlZ Q09 Qfb QY QaJ Qaz Qg7 Qar Qas QcP Qlu QWb QZ Qaa Qap QaE QaV QQ Qaq QJ QoQ QN QG QC0 QQ0 Q1i QTK QPE Q1o Q1n Q1m QyF.
Import QLQ Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import Q0n QcMS QlI QAu QjM QKE QcRu QX7 QXf QyE QMw QdMw QdNM QWM QSr Qli Qdk1.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma early_record_writer_cut {ow} input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(ow,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(Ydu(Yh f0))e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi7C a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(YkkT input ctxt s0 k lower a u e x0 ev rec YgI _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YiLk _ e x0 ev rec site args M Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor&Order&Ix&Handles).
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(Ykl3 input ctxt s0 k lower a u e x0 ev rec YgI _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi79 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
  Lemma quiet_writer {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Ygd op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder RM Lay Links W1 W2 site f args Name Here x p ls rt rv z At Ix Enter Eval Good.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Ygd op=f0)by reflexivity.
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YC4 s u h x z YgI _ site _ args p ls rt rv lower Hit Body Low At Here Enter Eval)as(Lz&Reach).
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiVp cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Ty:f=strlit "warm_address" \/(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")).
{ destruct(classic(f=strlit "warm_address"))as[->|Nw];[now left|right;exact(YJb f Name Ne Nw)]. }
destruct Ty as[->|Ty].
- destruct(YiVs s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiVn cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydz Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(early_record_writer_cut input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(YiVv cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydu(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
  Theorem quiet_cut_layout(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)op stmt pre r:let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Yjk Yns(effect_function YsO 5)stmt=true ->(exists mark,stmt=before_mark mark(Ydu(Yh(Ygd op)))) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh(Ygd op)))site f args) ->evaluate(stmt,h)=(r,pre) ->YaX r ->Layout pre.
Proof.
intros Layout Check Cut M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Layout x/\Yp3 h x ev).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) (L&High);split.
- exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L).
- intros q B;exact(eq_trans(Above q B)(High q B)). }
refine((fun Inv=>proj1(proj2(proj1(proj1 Inv)))) (YgYN h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre stmt YsO(fun _=>false)Yns r Check _ M _ _ _ Run Flow)).
- intros f B;now left.
- intros site f args[Name|Bad]Here x p ls rt rv z Visit0 Q Enter Body Good;[|discriminate Bad].
destruct Cut as(mark& ->).
destruct(Yg4 mark _ _ _ _ _ _ _ _(reached_root(Ydu(Yh(Ygd op)))h)Visit0 Here)as(site0&Visit&Here0).
exact(proj1(Wr site0 f args Name Here0 x p ls rt rv z Visit Q Enter Body Good)).
- intros q Sp No;rewrite Sp in No;discriminate No.
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[exact Seed|intros q B;reflexivity].
Qed.
Definition light_good op f:bool:=match first_mark_before_call(site_mark f)f(Yh(Ygd op))with|Some q=>cut_head f q&&Yjk Yns(effect_function YsO 5)(before_mark(site_mark f)(Ydu(Yh(Ygd op)))) |None=>false end.
Lemma lights_good:forallb(fun op=>forallb(light_good op)YFb)[244;250]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma lights_same:forall op,op=244 \/op=250 ->forall f,List.In f YFb ->before_mark(site_mark f)(Yh(Ygd op))=before_mark(site_mark f)(Ydu(Yh(Ygd op))).
Proof. intros op Op f I;destruct Op as[->| ->];destruct I as[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Theorem light_layout {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c x f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Ygd op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->List.In f YFb ->lreach(Yh(Ygd op))h c x ->YJ c f args ->Layout x.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder RM Lay Links W1 W2 If L Here.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Good:light_good op f=true).
{ pose proof(proj1(forallb_forall _ _)lights_good op ltac:(destruct Op as[->| ->];cbn;auto))as Q;exact(proj1(forallb_forall _ _)Q f If). }
unfold light_good in Good.
destruct(first_mark_before_call(site_mark f)f(Yh(Ygd op)))as[q|]eqn:Fm;[|discriminate Good].
apply andb_true_iff in Good as[Hd Check].
destruct(YsW(site_mark f)f _ q h x c args Fm L Here)as(mid&Path&Rest).
pose proof(head_state f q mid c x args Hd Rest Here)as ->.
destruct(YfS _ _ _ _ _ Path)as(pre&Run&Data).
rewrite(lights_same op Op f If)in Run.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
pose proof(quiet_writer input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2)as Wr.
pose proof(quiet_cut_layout h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X op _ pre None Check(ex_intro _ _ eq_refl)Mh Fr Gap(YeG s h ev rec MG Ex)Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr Run Logic.I)as Q.
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B&_).
pose proof(Y8 _ _ _ _ L)as Rc.
refine(YtI cacheTag pre mid bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd(eq_sym Data))(conj _(conj _ _))).
- rewrite D0;exact(YbH _ _ _ _ Rc).
- rewrite B;exact(reached_byte_order _ _ _ _ Rc).
- intros;now rewrite(f_equal fst(eq_sym Data):memory mid=memory pre).
Qed.
End TrackCache.
End Qev9.
Module QevA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkc Qb1 Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu QMw QCC.
Import Parameters SourceSemantics.
Import Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qkc QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qdjz Qdjx QJe Qag Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv Qlk Q0m QEt Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx Qkc.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 Qqi QcOa Qzi Q0f QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp.
Import Qhl QaT Q0Q QR6 QwK QHf Qec QX7 QlZ Q09 Qfb.
Import Qag QoQ QWb QSf Qco Qa7 QfZ QaG Qah QYI Qll QZX QZP QIF Qb1 Qap Q0B Q0A QkF QZO QO0 QbYw Q0V QbZ Qas QT QdM QaF QbJ Qft QbD Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG QiM Qat Q0b Q1l QC0 QQ0 Qc5 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QlS QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbP QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 QbZ Qas.
Import QdM Qco FrameIterationWork QbJ QbD Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn Qtw QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu QMw Qb1 QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN Qkc QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qag Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl QbZ QhH Qb1 QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qag Qca Qcu Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK.
Import QkF Qat Qux Qqi QdE QiM QtY QtI Qft Qq7 Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ Qq8 QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qft Qpf QFd QyE QEI Qlk.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qag Qca Qil QiK QaG QnN QmD Qn2 QbP QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qq7 Qdl QbZ Qas.
Import QdM Qco QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw QaR QN QG QkK QkF Qat Qux Qqi QdE QiM QtI QNA QEt Qcu Qkc Qb1 Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu QMw QCC QQv QKE Qdjz Qdk0 Qdk1 Qev9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yax(quiet_op b))).
Theorem slab_light_round op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->(op=244 \/op=250) ->reached Yz s(Yh(Ygd op))h ->Yj h=Yj s ->forall f c y args b ls rt,List.In f YFb ->lreach(Yh(Ygd op))h c y ->YJ c f args ->QJ.entry_call y f args b ls rt ->sees_slab b(set_locals ls(dec_clock y)).
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Site Begin Late Op Hit Eq f c y args bb ls rt In L Here En.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity).
pose proof(Yvk start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybx s ev 168)as C1;pose proof(Ybx s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YyV s floor0 ev aa ak msg Access Wl)as(W1&W2).
set(cacheTag:=(item,(0,address)):YfQ).
set(Xs:=YnF s((ev,rec)::tail)).
assert(Seed:YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb Xs).
{ split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact Rows. }
pose proof(light_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb Xs c y f args D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Fr Gap(proj1 X)Seed Buf Arena Runtime Layout Wl W1 W2 In L Here)as Ly.
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _ L))as Ry.
refine(small_body f y args bb ls rt(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Ry))_(pinned_slab cacheTag input ctxt s0 k s y _ bs pl rows n bo arr tx log buf msg fence first ws kb Xs D Site Ry Work Seed Ly)En).
destruct In as[<-|[<-|[]]];cbn;auto.
Qed.
Theorem slab_quiet_round b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start Yz s ->Yj s=Yj x ->late_run lower Yz s ->reached Yz s(quiet_body b)h ->Yj h=Yj s ->sees_slab(quiet_body b)h.
Proof.
intros D start U Prior OH Site Begin Late Hit Eq;pose proof OH as(_&Bank&_).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yj h=Yj x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(YeG x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(Yft h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(read_quiet_shape b)as(_&_&_&Ok&Kc).
refine(Qdk4.ready_lexical(strlit "generic_call"::YFb)(quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;apply orb_true_iff in N as[N|N].
2:{ assert(Bd:quiet_body b=Yh(Ygd(quiet_op b)))by(destruct b;reflexivity).
apply existsb_exists in N as(g0&Ing&Eg0);apply bool_decide_spec in Eg0;subst g0.
rewrite Bd in Hit,L.
exact(slab_light_round(quiet_op b)input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior OH Site Begin Late ltac:(destruct b;auto)Hit Eq f c y args p ls rt Ing L Here En). }
apply bool_decide_spec in N;subst f.
destruct(YlId b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Y8 _ _ _ _ L)as Ry.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qca.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YwF input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yax(quiet_op b)=guestFn_op_staticcall \/Yax(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yax(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(Ydu(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymc g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdEI(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(Qev7.generic_quiet_ready g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(Ye8 input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma slab_quiet_covered b f k:bodyof f=quiet_body b ->opcode_slab f k.
Proof.
intros B;unfold opcode_slab,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
refine(slab_quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem slab_delegatecall_covered:opcode_slab(strlit "op_delegatecall")244.
Proof. apply(slab_quiet_covered true);vm_compute;reflexivity. Qed.
Theorem slab_staticcall_covered:opcode_slab(strlit "op_staticcall")250.
Proof. apply(slab_quiet_covered false);vm_compute;reflexivity. Qed.
End QevA.
Module QevB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qp2 Qdl QbZ QhH QdM Qmj Qap QbJ QbD Qbu Qhb QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO Qk4 Qfb QkK Qm4 Qgv QjV.
Import QuQ QrQ.
Import QfL Qec Qc5 QdE QhE QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QlS QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK QD3 QFj QH8 Qxd QCp QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QfZ QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qp2 Qmj Qhb QoY Qqv Qll QrK QrJ QrB QrO Qk4 Qm4 Qgv QuQ QrQ QfL Qec Qc5 Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qcp Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 Qa2 QmB Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QjV QsG QeW Qmz QcK QkQ Qcl Qcn Qd6.
Import Qu0 QvX QuO QvT IRBackCapBuilderShift.
Import QhE Qvc Qdl QbZ Qas.
Import QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK QkF Qat Qux QdE QiM QtI Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qai QJ Qaj QQz QN QG QYd Qdl Qw7 QWL QaR QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qdjz Qdjx QJe Qd3 Qcs5 QpG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qp2 Qdl QbZ Qas QhH QdM Qmj QaF Qa3 Qap QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qhb QhV Qai QoY QJ Qab Qaj Qd3 Qqv Qll QrK QrJ QrB QrO QhK QgQ Qk4 QfI QfJ Qfb QaR QN QG QkK Qm4 Qgv Qi4 QjV QT QaJ QuQ QrQ Qcp QfL Qec Qc5 QdE QhE QkQ Qv9.
Open Scope N_scope.
Import Qca QtY QdcL QCC Qu0 QuX QuO.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Import Qdjz Qdk0 Qdk5.
Theorem slab_destruct_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaC x ev rec tail ->YiQ bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->reached Yz s opcode h ->Yj h=Yj s ->sees_slab opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);rewrite Begin;exact Bf).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yfh bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yta x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
  assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YkS s)by exact(Ykf x s Begin Core0).
assert(Links:Yav s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaC s ev rec tail).
{ unfold YaC;rewrite Eg;exact(conj Ev(conj Cur(Yhj x s ev rec _ Em Spill))). }
assert(Reads:Yb0 s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Ygl s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(YgQ x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:Yu7 s).
{ exact(YEJ x s Begin Order). }
assert(Fields:Yt9 s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(Yi27 s ev rec tail l Os Ca X)))))). }
  destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\ forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcF s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YBw s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(_&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
refine(destruct_slab_any input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)D U Prior Site Fetch Late Layout(proj2(proj2(proj2 Ls)))Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _(conj Rows Place)Hit Eq).
- intros q I d size b len[Pkt|Part]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+exact(Sep q I d size b len(or_intror Part)Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
Import Qmz.
Import QcK QkQ Qcl Qcn Qd6 Qu0 QvX QuX QuO.
Import QvT IRBackCapBuilderShift QhE.
Import Qvc.
Import Qdl QbZ Qas QdM QaF FrameIterationWork QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QaR QN QG QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qc5 QyF QAO QxZ QPL QlM Quo QEm.
Open Scope N_scope.
Import Qca QCC.
Local Opaque evaluate Yi guestAst evaluate_decls.
Theorem slab_selfdestruct_covered:opcode_slab(strlit "op_selfdestruct")255.
Proof.
unfold opcode_slab,opcode_place.
assert(B:bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity);rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(slab_destruct_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
End QevB.
Module QevC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qcl Qcn QgJ Qnn Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QkF Qat QtY QtI QyF QAO QxZ QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import Qnn Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qkm QtY.
Import QAM QxZ QlM Qsz Quo.
Import Parameters SourceSemantics.
Import Qap Qfp QbF QJ QN QG Qdl Qsz.
Import SiteTracker.
Import Qdjz Qdjx QJe.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QAM Qsz QXN Qdjz Qdk0 Qev8 QevA QevB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Lemma call_slab:List.Forall(fun c=>opcode_slab(fst c)(snd c))YFw.
Proof. repeat constructor;[exact slab_call_covered|exact slab_callcode_covered|exact slab_delegatecall_covered|exact slab_staticcall_covered|exact slab_selfbalance_covered|exact slab_selfdestruct_covered]. Qed.
Theorem rounds_slab_seen:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->sees_slab(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->sees_slab(bodyof(fst c))h)_ call_slab)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Theorem rounds_slab:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YFw ->forall z,reached YR h(bodyof(fst c))z ->slab_reads(bodyof(fst c))z).
Proof.
refine(Ya8 _ _ _(Yab _ _ YlJi rounds_slab_seen)).
intros input ctxt s0 k(A&B)E h At c I z Rz;exact(both_reads _ z(A E h At c I z Rz)(B E h At c I z Rz)).
Qed.
End QevC.
Module QevD.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qdl Qap Qbu Qll QrK QrJ QrB QrO.
Import QhE Qf1.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK Qcl Qcn QgJ Qnn Qu0 Quv QuO.
Import IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas FrameIterationWork Qbu QJ Qab Qvk QfI QN QG.
Import QkF Qat QtY QtI QyF QAO QxZ Qav QlM Quo QEm.
Import byte.
Import QDe QpI Qdx QAL Qwz Qby QDs Qy3 QlZ QIC QID QIz QIK Qoj QFj QH8 Qxd QoQ.
Import QJu MessageFields.
Import Qa7 QFf QJj QjJ QiZ QK4 QaM QgI Qra QFd QyE.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qll QrK QrJ QrB QrO Qq1 QoF QqG Qoz QnZ Qlj Qne QhK QgQ Qn6 QqK QpB QpX Qn8 Qq6 Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QY Qng.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK Qcl Qcn QgJ.
Import Qnn Qu0 Quv QuO IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import FrameIterationWork Qbu.
Import QJ Qab Qvk QfI QN QG QkF Qat QtI Qkm QtY.
Import QAM QxZ QlM Qsz Quo Qav.
Import Parameters SourceSemantics.
Import Qap Qfp QbF QJ QN QG Qdl Qsz.
Import SiteTracker.
Import Qdjz Qdjx QJe.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas FrameIterationWork Qa3 QaP QaH QJ QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB QcG QN QG Qa2.
Import QpX QcJ QfI Qn8 QgZ Qbp QT Qq6 QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh QfW Qfp Ql5 Qa2 Qbp QaP Qjv QgZ.
Import QT Qca Qil QiK QnN QmD Qn2 QbF QaH QmV QjF Qna QJ Qab QY Qng QN QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK Qcl Qcn QgJ.
Import FrameIterationWork Qnn.
Import Qu0 Quv QuO QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QiA Qcg Qhf.
Import QSs QAM Qsz Qdjz Qdk0 QXN Qdk7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.
  Definition read_family:=Eval vm_compute in List.map(fun c:funname*N=>(fst c,YjQ(bodyof(fst c))))reader_codes.
Example read_checks:List.forallb(fun c=>let f:=fst c in round_check f(snd c) &&forallb(YqG[f](YlQ f)(YmW f))(functions guestAst) &&Qav.excludes_site(YlQ f)(YmW f)YR&&forallb(YaD(fun p=>Yj2 p(bodyof f))(in_list(pick read_family f)))(functions guestAst) &&forallb(Qav.excludes_site(fun p=>Yj2 p(bodyof f))(in_list(pick read_family f)))(YBP(bodyof f)) &&forallb(in_list(pick read_family f))(ep_callees(bodyof f)) &&YlQ f(bodyof f))reader_codes=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reader_slab:List.Forall(fun c=>covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->slab_reads(bodyof(fst c))h))reader_codes.
Proof.
apply List.Forall_forall;intros c I;destruct(readers_covered c I)as(A&B).
refine(Ya8 _ _ _(Yab _ _ A B)).
intros input ctxt s0 r(X&Y)E head x s h Pl;exact(both_reads _ h(X E head x s h Pl)(Y E head x s h Pl)).
Qed.
Theorem rounds_read:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c reader_codes ->forall z,reached YR h(bodyof(fst c))z ->slab_reads(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->slab_reads(bodyof(fst c))h)_ reader_slab)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)read_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End QevD.
Module QevE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Qav Qap QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qad Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QaJ QJg QcLY QKi Qaa QcLZ QbSV QcLa QaF Qb2 QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Qav Q0n QcMS QKE.
Open Scope N_scope.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Import QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qad Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 QmW Qkh QaF QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY QdU Qng Qaw Qah Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn Qah QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QCC QQv QSk.
Open Scope N_scope.
Import QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN QTD.
Open Scope N_scope.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap QdE Qah Qac QaG QiD QiZ Qav Qab.
Import extra.
Import Qfa Qgu Qfx Qaw QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QT QU Qaa Qap QQ Qhl Qbu Qab QN Qat QaT Q3n Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Qas Qgu QU Qaw Qee Qah QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj QY QN QG QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD Qas QT QU Qaa Qap QaG QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QXo Qas QT QU Qee Qaa Qah QQ Qbu Qac Qai QJ Qab Qaj QY QN QG QdU Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY QaJ Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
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
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import QSk Qdjz Qdjx QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import QCk Qhl QaT Q0Q QR6 QwK QHf QU QQX QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qaa Qfx Qgu Qaq Qac Qfa QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 Qjx QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QaJ QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import QU.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI Qb2 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx QiD.
Import QCk Qhl QaT Q0Q QR6 QwK QHf QU QQX QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qaa QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QaJ QN QG Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QiD QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QaY QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 Qjx QpX Qo7 Qn4 QqC Qn8 QaJ QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QU Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QEa QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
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
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno QhH Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ Qk4 QY Qi4 QT QaJ QuQ QrQ QfL.
Import QdE Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import Qaq Qy3 QcOa Qzi Q0f Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QuF QtI QyF QLQ QAO Qav QlM Q76 Qsz Quo QKE QEm Qdk1 Qdjz.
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
Import QiD Qzv QE4 Qdl Qas QT QU Qaw QaF Qah QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import QiD Qdl Qas Qb2 QdM QaF QbJ Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ Qaw Qah QU QT.
Import Qap Qbu Qaj QcK Qqv Qoj Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qaa Qad Qzv Qsz QKE QMw QdcJ QdcK Qca.
Import extra.
Import QdcL QdcJ Qdjz Qdk0 QVT.
Import QKE QSk Qdk0 Qdk1 QFr Qdk5 QiD QV9 Qdk6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QCC QdcO QdcN QTD Qdk7 QevD Q7c Qu0 Quv QtY Qf1 Qoj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation wacb:=(Yh guestFn_warm_after_charge).
Local Abbreviation wac:=(strlit "warm_after_charge").
Local Abbreviation read_names:=[strlit "get_account";strlit "ext_code_of"].
Lemma entry_tables {F}(y:state 64 F)ls bs pl rows n bo arr tx log builder msg fence first:Yak y bs pl rows n bo arr tx log builder msg fence first ->Yak(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YxO y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl). Qed.
  Lemma warm_link_sets {F}(e u:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:mapped e ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ybi e ev msg ->Yak e bs pl rows n bo arr tx log builder msg fence first ->reached warmb e setb u ->set_ok u.
Proof.
intros M Ex Links Rm At.
destruct(YlJp warmb e u(proj1 M)(proj2 set_scopes)At)as(c&x&args&b&ls&rt&L&Here&En& ->).
cbn[Yh guestFn_warm_address body]in L.
destruct(FirstDirectRows.YeWE _ e x _ _ c _ args L Here ltac:(vm_compute;reflexivity))as(-> &_&Ea).
rewrite<-Ea in En.
exact(YlJl e 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first M Rm Ex Links(or_introl eq_refl)En).
Qed.
Lemma charge_warms {F}(e x:state 64 F)c args:lreach wacb e c x ->YJ c(strlit "warm_address")args ->x=e.
Proof.
intros L Here;cbn[Yh guestFn_warm_after_charge body]in L.
destruct(tseq _ e _ _ e c x(lr0 _ _)L)as[(-> & ->)|[In|(u&_&_&At)]].
- contradiction Here.
- destruct(tif _ e _ _ _ e c x(lr0 _ _)In)as[(-> & ->)|(w&_&_&At)];[contradiction Here|].
destruct(negb _);[exact(proj2(QCJ.call_leaf _ _ _ _ _ At))|exfalso;exact(Yfj _ _ _ _ _ _ At Here eq_refl)].
- exfalso;exact(Yfj _ _ _ _ _ _ At Here eq_refl).
Qed.
Example charge_scope:excludes_site warm_mark(fun f=>YlJw f||warm_safe f)wacb=true.
Proof. vm_compute;reflexivity. Qed.
Theorem charged_warm_sets {F}(e v u:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:mapped e ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ybi e ev msg ->Yak e bs pl rows n bo arr tx log builder msg fence first ->reached wacb e warmb v ->reached warmb v setb u ->set_ok u.
Proof.
intros M Ex Links Rm At Su.
destruct(Yh9 warm_mark YlJw warm_safe warm_closed_all wacb e _ v(proj1 M)charge_scope At(proj1 warm_self))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(charge_warms e x c args L Here)as ->.
pose proof(Qca.entry_body e _ _ _ _ _(proj1 M:code e=Yi)En)as Eb;change(bodyof(strlit "warm_address"))with warmb in Eb;subst b.
assert(v=set_locals ls(dec_clock e))as ->by exact(Yor warmb _ v(proj2 warm_self)(proj1 warm_self)(proj1 M:code(set_locals ls(dec_clock e))=Yi)In).
exact(warm_link_sets(set_locals ls(dec_clock e))u ev bs pl rows n bo arr tx log builder msg fence first M Ex Links(entry_tables e ls _ _ _ _ _ _ _ _ _ _ _ _ Rm)Su).
Qed.
  Definition warm_code(b:prog 64):Prop:= (exists chg k sh f T,b=account_code chg k sh f T/\Yeo(effect_function YcN 3)chg=true/\hasc wac chg=false/\ hasc wac(panLang.DecCall k sh f[panLang.Var Local(strlit "addr")]T)=false) \/b=copy_prefix Ytf.
Section Reach.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Local Abbreviation good:=(fine h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb).
Theorem warm_site body c y args:mapped h ->warm_code body ->good h ->lreach body h c y ->YJ c wac args ->good y.
Proof.
intros Mh Code Fi At Here.
Local Ltac away:=vm_compute;reflexivity.
Local Ltac step L F A Here L' F' A':=let z:=fresh "z" in let v:=fresh "v" in let Sh:=fresh "Sh" in lazymatch type of F with fine ?h ?root ?stack ?ev ?rec ?tail ?l ?bs ?pl ?rows ?n ?bo ?arr ?tx ?log ?builder ?msg ?fence ?first ?ws ?item ?kb _=>lazymatch type of A with lreach _ _ ?c ?y=>lazymatch goal with Mh:mapped h|-_=>lazymatch type of Here with YJ _ ?g ?args=>destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L F A Here ltac:(away)ltac:(away))as(v&z&Sh&F' &L' &A')end end end end.
destruct Code as[(chg&k&sh&f&T& -> &Cc&Nc&Nt)| ->].
- pose proof(lr0(account_code chg k sh f T)h)as L0.
step L0 Fi At Here L1 F1 A1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y wac args L1 F1 A1 Here ltac:(away))as(v2&z2&F2&_&L2&A2).
step L2 F2 A2 Here L3 F3 A3.
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh chg _ u3 c y wac args Cc Nc L3 F3 A3 Here)as(u4&E&F4&L4&A4).
destruct(tseq _ h _ _ u4 c y L4 A4)as[(-> & ->)|[In|(u&_&_&A5)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ A5 Here Nt)].
destruct(QCJ.call_leaf _ _ _ _ _ In)as(_& ->);exact F4.
- pose proof(lr0(copy_prefix Ytf)h)as L0.
step L0 Fi At Here L1 F1 A1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y wac args L1 F1 A1 Here ltac:(away))as(v2&z2&F2&_&L2&A2).
step L2 F2 A2 Here L3 F3 A3.
step L3 F3 A3 Here L4 F4 A4.
step L4 F4 A4 Here L5 F5 A5.
step L5 F5 A5 Here L6 F6 A6.
step L6 F6 A6 Here L7 F7 A7.
step L7 F7 A7 Here L8 F8 A8.
step L8 F8 A8 Here L9 F9 A9.
step L9 F9 A9 Here La Fa Aa.
lazymatch type of La with lreach _ _ _ ?u=>set(ua:=u)in*end.
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh Ye7 _ ua c y wac args ltac:(away)ltac:(away)La Fa Aa Here)as(u4&E&G4&M4&B4).
destruct(tseq _ h _ _ u4 c y M4 B4)as[(-> & ->)|[In|(u&_&_&Az)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ Az Here ltac:(away))].
destruct(QCJ.call_leaf _ _ _ _ _ In)as(_& ->);exact G4.
Qed.
End Reach.
  Definition charge_only(f:funname):bool:=bool_decide(f=wac).
Definition ext_only(f:funname):bool:=bool_decide(f=strlit "ext_code_of").
Definition sets_scope(p:prog 64):bool:=excludes_site warm_mark(fun f=>charge_only f||warm_safe f)p&&excludes_site get_mark(fun f=>ext_only f||YBL f)p.
Theorem reader_sets body input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reader_code body ->warm_code body ->sets_scope body=true ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s body h ->Yj h=Yj s ->YkI body h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Code Warm Ok Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yj h=Yj x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YjR h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Ygw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Ykf x h Eh Core0))as Handles.
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime(Ykf x s Begin Core0)))as(Floor&KeyOrder&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(YgQ x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(YoN s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yem x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
apply andb_true_iff in Ok as(OkW&OkG).
intros d v u[->| ->]Rd Ru.
- destruct(Yh9 get_mark ext_only YBL get_closed body h _ v(proj1 Mh)OkG Rd get_self)as(f&c&y&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
destruct(reader_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body start lower c y(strlit "ext_code_of")args M(Yaa _ _ _ D)U Prior Rh(fun p w At=>Late p w(reached_trans _ _ _ _ _ _ Rh At))Code Fi L Here ltac:(cbn;auto))as(Fy&Ay& ->).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
set(en:=set_locals ls(dec_clock y))in*.
assert(Fe:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb en)by exact(fine_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y en eq_refl Fy).
destruct Fe as((a&bb& (_&_&_& (Idx&_))) &_).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Qca.entry_body y _ _ _ _ _(proj1 My:code y=Yi)En)as Eb;change(bodyof(strlit "ext_code_of"))with extb in Eb;subst b.
assert(Arg:Ya en(strlit "addr")(ev+n2w 240)%w).
{ pose proof En as(vs&Av&Look&_);cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Ay;rewrite Ay in Av;injection Av as<-.
rewrite(proj1 My)in Look;unfold lookup_code in Look.
assert(F2:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite F2 in Look;(destruct(andb _ _)in Look;[|discriminate Look]);injection Look as<- _;unfold Ya,en;cbn[set_locals locals];reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ Rh(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En))as Ab.
refine(YlJs input ctxt s0 k en v u lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Ab U Prior _ In _ Ru).
+exists(ev+n2w 240)%w;exact(conj Floor(conj KeyOrder(conj Idx(conj Arg(or_introl Range))))).
+exact(Late _ _(reached_trans _ _ _ _ _ _ Ab In)).
- destruct(Yh9 warm_mark charge_only warm_safe warm_closed_all body h _ v(proj1 Mh)OkW Rd(proj1 warm_self))as(f&c&y&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(warm_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body c y args Mh Warm Fi L Here)as Fy.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
pose proof(Qca.entry_body y _ _ _ _ _(proj1 My:code y=Yi)En)as Eb;change(bodyof wac)with wacb in Eb;subst b.
destruct Fy as((a&bb& (_&_& (St&RM&_&Child) &_)) &_).
exact(charged_warm_sets(set_locals ls(dec_clock y))v u ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first My(proj1 St)Child(entry_tables y ls _ _ _ _ _ _ _ _ _ _ _ _ RM)In Ru).
Qed.
Lemma warm_shapes c:List.In c reader_codes ->warm_code(bodyof(fst c)) /\sets_scope(bodyof(fst c))=true.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];(split;[|vm_compute;reflexivity]);cbn[fst].
- assert(B:bodyof(strlit "op_balance")=Yh guestFn_op_balance)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),YBD;split;[exact op_balance_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodesize")=Yh guestFn_op_extcodesize)by(vm_compute;reflexivity);rewrite B.
left;exists YAy,(strlit "code"),(Comb[One;One]),(strlit "ext_code_of"),size_tail;split;[exact op_extcodesize_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodehash")=Yh guestFn_op_extcodehash)by(vm_compute;reflexivity);rewrite B.
left;exists Yka,(strlit "a"),One,(strlit "get_account"),hash_tail;split;[exact op_extcodehash_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodecopy")=Yh guestFn_op_extcodecopy)by(vm_compute;reflexivity);rewrite B.
right;exact Yffq.
Qed.
Lemma reader_sets_covered:List.Forall(fun c=>YlK3(fst c)(snd c))reader_codes.
Proof.
apply List.Forall_forall;intros c I;destruct(reader_shapes c I)as(Code&_);destruct(warm_shapes c I)as(Warm&Ok).
unfold YlK3,opcode_place;refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(reader_sets _ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Code Warm Ok Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia.
Qed.
  Theorem rounds_read_sets:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c reader_codes ->forall z,reached YR h(bodyof(fst c))z ->YkI(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->YkI(bodyof(fst c))h)_ reader_sets_covered)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)read_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold Qf1.named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End QevE.
Module QevF.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ.
Import Parameters.
Import HostMemory.
Import Qas QT QU QQ QJ Qab Qnu QN QaT QaJ Qat QiA QlQ QZ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QaD Qau QlM Qdjv QJe.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP Qot QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay QZ Qa7 Qum QbM Qab.
Import QU QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD QZ Qgp Qcs QzL Qap QaX Qbp Qbu Qab QtW QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY QT Qkz QU QeG Qa3 QaQ QAa QQ QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qao Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 QiA QlQ QyD QJ QeC Qfo.
Import QaJ QaD Qhl QTD QnC.
  Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getb:=(Yh guestFn_htab_get).
Definition pair_ret:=Comb[panLang.One;panLang.One].
Definition row_args(k:mlstring):list(exp 64):=[panLang.Load panLang.One(Op asm.Add[Var Global k;panLang.Const(n2w 48)]);Var Local(strlit "code_hash")].
Definition memeq_args:list(exp 64):=[Var Local(strlit "code_hash");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)].
Definition block_get:prog 64:=panLang.Call(Some(Some(Local,strlit "w"),None))(strlit "htab_get")(row_args(strlit "bs")).
Definition code_rest:prog 64:=match getc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition code_if1:prog 64:=match code_rest with Seq a _=>a|_=>panLang.Skip end.
Definition code_q2:prog 64:=match code_rest with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition code_if2:prog 64:=match code_q2 with Seq a _=>a|_=>panLang.Skip end.
Definition code_if3:prog 64:=match code_q2 with Seq _(Seq _(Seq a _))=>a|_=>panLang.Skip end.
Definition code_tail:prog 64:=match code_q2 with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma code_layout:getc=DecCall(strlit "eq")panLang.One(strlit "memeq")memeq_args(Seq code_if1(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))).
Proof. vm_compute;reflexivity. Qed.
Lemma code_ifs:(exists e v,code_if1=If e(panLang.Return v)panLang.Skip) /\(exists e v,code_if2=If e(panLang.Return v)panLang.Skip).
Proof. split;do 2 eexists;vm_compute;reflexivity. Qed.
Definition same_as(o:option N)n:bool:=match o with Some m=>m=?n|None=>false end.
Lemma same_as_eq o n:same_as o n=true ->o=Some n.
Proof. destruct o as[m|];cbn;[intro H;apply N.eqb_eq in H;now subst|discriminate]. Qed.
Definition part_walk p:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in lwalk lean_rate T X P(set_only_row::low_high T X P)200[]p.
Definition eq_walk:option N:=option_map fst(op_rows more_extras(strlit "memeq")[top;top;(32,32)]).
Definition part_fees:=Eval vm_compute in(or_zero eq_walk,(or_zero(part_walk code_if1),(or_zero(part_walk code_if2),(or_zero(part_walk code_if3),or_zero(part_walk code_tail))))).
Print part_fees.
Definition eq_fee:N:=Eval vm_compute in fst part_fees.
Definition if1_fee:N:=Eval vm_compute in fst(snd part_fees).
Definition if2_fee:N:=Eval vm_compute in fst(snd(snd part_fees)).
Definition if3_fee:N:=Eval vm_compute in fst(snd(snd(snd part_fees))).
Definition tail_fee:N:=Eval vm_compute in snd(snd(snd(snd part_fees))).
Lemma parts_checked:same_as eq_walk eq_fee&&(same_as(part_walk code_if1)if1_fee&&(same_as(part_walk code_if2)if2_fee&&(same_as(part_walk code_if3)if3_fee&&same_as(part_walk code_tail)tail_fee)))=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition code_sum:N:=YA getc+(eq_fee+((1+(if1_fee+ (YA(DecCall(strlit "w")pair_ret(strlit "htab_get")(row_args(strlit "ts"))(Seq code_if2(Seq block_get(Seq code_if3 code_tail))))+(QdUs.get_60+ (1+(if2_fee+(1+((YA block_get+(QdUs.get_60+0))+(1+(if3_fee+tail_fee)))))))))) -lean_rate*0)).
Definition code_fee:N:=Eval vm_compute in code_sum.
Lemma code_sum_is:code_sum<=code_fee.
Proof. vm_compute;discriminate. Qed.
Definition code_row:YbJ:=(strlit "get_code",([top;top],code_fee)).
Print code_fee.
  Definition code_here {F}(e:state 64 F):Prop:=exists bs pl rows n bo arr tx log builder msg fence first,Yak e bs pl rows n bo arr tx log builder msg fence first.
Lemma code_here_same {F}(s t:state 64 F):code_here s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->code_here t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&R)M G D B.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi;exact(FirstDirectRows.YgW s t _ _ _ _ _ _ _ _ _ _ _ _ R M G D B).
Qed.
Lemma get_entry {F}(u:state 64 F)key base c rest b ls rt:panSem.code u=Yi ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u(strlit "htab_get")(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])::rest)b ls rt ->b=getb/\exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u base c=panSem.Word tab.
Proof.
intros C Kb En.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(getb,pair_ret)))by(vm_compute;reflexivity).
split;[exact(QgJ.lookup_body u _ _ _ _ _ _ _ _ C En D)|].
destruct En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load panLang.One(Op asm.Add[Var Global key;panLang.Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(QC5.ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C,D in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma row_get_alive {F}(u:state 64 F)k b ls rt:mapped u ->has_heap u ->code_here u ->(k=strlit "ts" \/k=strlit "bs") ->QJ.entry_call u(strlit "htab_get")(row_args k)b ls rt ->Ycl lean_rate(set_locals ls(dec_clock u))b QdUs.get_60.
Proof.
intros M H(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ru)Kk En.
pose proof Ru as(hp&old&fresh&warm&_&_&_&_&_&Fm&Mf&_&Bs&Ts&_).
assert(Sel:exists o,In(Build_record_table 48 32 32(match o with transaction_fields=>8|_=>32 end))(owner_rows o) /\FLOOKUP(globals u)k=Some(ValWord(owner_record o bs tx msg))).
{ destruct Kk as[->| ->];[exists transaction_fields|exists block_fields];(split;[cbn;tauto|assumption]). }
destruct Sel as(o&Row&Gk).
destruct(get_entry u k _ 48 _ b ls rt(proj1 M)Gk En)as(-> &tab&T&Cell).
set(en:=set_locals ls(dec_clock u)).
assert(Rn:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(FirstDirectRows.YgW u en _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl).
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(unfold YS,Qb3.Yai;right;split;reflexivity).
assert(In0:YD fence(w2n first-w2n fence)fence)by(split;[apply N.le_refl|lia]).
destruct(Qaz5.YeVW en bs pl rows n bo arr tx log builder msg fence first o _ tab fence(w2n first-w2n fence)fence Rn Row Cell Own In0 M T)as(hp' &r&Rd&_).
exact(QdUs.YP1 lean_rate en hp' r Rd H).
Qed.
Lemma get_step {F} k sh q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "htab_get")(row_args(strlit "ts"))q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "htab_get")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma eq_step {F} k sh a q(s en:state 64 F):panSem.code s=Yi ->child_run(DecCall k sh(strlit "memeq")a q)s q en ->memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s.
Proof.
intros C Cr;inversion Cr;subst;[repeat split;reflexivity|].
match goal with E:entry_call s _ _ ?b ?l ?r,R:evaluate(?b,_)=_|-_=>destruct(FirstDirectRows.reader_entry s _(strlit "memeq")_ b l r _ C ltac:(vm_compute;reflexivity)E R)as(Q1&Q2&Q3&Q4&_)end.
repeat split;assumption.
Qed.
Lemma top_ranged(u:panSem.v 64):ranged top u.
Proof. destruct u as[[w]| |];cbn;try exact I;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;unfold inside,top;cbn[fst snd];lia. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid YmN.
Theorem code_row_alive {F}(root:prog 64)(start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) -> (forall u,reached root start setb u ->set_ok u) ->(forall e,reached root start getc e ->code_here e) ->Ybs lean_rate root start code_row.
Proof.
intros Given Pre Hot Sets Here ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd code_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(getc,pair_ret)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
pose proof(Here s At)as Tb.
pose proof(op_rows_hold root start more_extras Given)as Ts.
assert(Rs:List.Forall(Ybs lean_rate root start)(set_only_row::low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)))by(constructor;[exact(set_row_holds root start Sets)|exact(low_high_hold root start Given Pre Hot)]).
pose proof parts_checked as K;apply andb_true_iff in K as(K0&K);apply andb_true_iff in K as(K1&K);apply andb_true_iff in K as(K2&K);apply andb_true_iff in K as(K3&K4).
apply same_as_eq in K0,K1,K2,K3,K4.
assert(Walk:forall p n(u:state 64 F),part_walk p=Some n ->reached root start p u ->mapped u ->has_heap u ->Ycl lean_rate u p n).
{ intros p n u Q R Mu Hu;exact(lwalk_ok lean_rate _ _ _ _ root start Ts(op_loops_hold _ _)(few_paid_hold root start Given Pre Hot)Rs 200%nat p[]n u Q R Mu Hu(knows_none _ u)). }
refine(YiT _ _ _ _ _ _ code_sum_is);unfold code_sum.
assert(A0:reached root start getc s)by exact At;clear At;rename A0 into At.
rewrite code_layout in At.
match goal with|-Ycl _ _ ?p _=>change p with getc end;rewrite code_layout at 1.
destruct code_ifs as((e1&v1&S1) & (e2&v2&S2)).
assert(Kn:knows s[(strlit "code_hash",top);(strlit "addr",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(Ydc _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
apply(Yzn lean_rate 0);[exact M|exact H| |vm_compute;reflexivity|intros;lia|].
{ intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
unfold eq_walk in K0;destruct(op_rows more_extras(strlit "memeq")[top;top;(32,32)])as[[a1 ret]|]eqn:Tq;[|discriminate K0];cbn[option_map fst]in K0;injection K0 as Ka;rewrite<-Ka.
assert(Tq2:op_rows more_extras(strlit "memeq")(List.map(range[(strlit "code_hash",top);(strlit "addr",top)])memeq_args)=Some(a1,ret))by(rewrite<-Tq;f_equal;vm_compute;reflexivity).
exact(proj1(YEH root start(op_rows more_extras)Ts(strlit "memeq")memeq_args a1 ret _ vs1 b1 ls1 rt1 s[(strlit "code_hash",top);(strlit "addr",top)]r t k Tq2(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)). }
intros en Cr Me He _.
destruct(eq_step _ _ _ _ s en(proj1 M)Cr)as(Q1&Q2&Q3&Q4).
pose proof(code_here_same s en Tb Q1 Q2 Q3 Q4)as Te.
pose proof(reached_child _ _ _ _ _ _ At Cr)as Re.
apply YiA;[exact(Walk _ _ en K1(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ _))Me He)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
rewrite S1 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YuU;[exact Me|intros b ls rt En;exact(row_get_alive en _ b ls rt Me He Te(or_introl eq_refl)En)|].
intros en2 Cr2 M2 H2 _.
destruct(get_step _ _ _ en en2(proj1 Me)Cr2)as(P1&P2&P3&P4).
pose proof(code_here_same en en2 Te P1 P2 P3 P4)as T2.
pose proof(reached_child _ _ _ _ _ _ Ru Cr2)as R2.
apply YiA;[exact(Walk _ _ en2 K2(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _))M2 H2)|].
intros u Eu _;pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ en2 u Eu))as R3.
rewrite S2 in Eu;pose proof(QdUs.if_skip_none _ _ _ _ Eu)as ->;clear Eu.
apply YiA.
- apply alive_call;[exact M2|intros b ls rt En;exact(row_get_alive en2 _ b ls rt M2 H2 T2(or_intror eq_refl)En)|vm_compute;reflexivity|intros dst tag key h Q;discriminate Q|intros dst tag key h x Q;discriminate Q].
- intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ en2 u Eu))as R4.
pose proof(YI _ _ _ _ Eu M2)as Mu.
apply YiA;[exact(Walk _ _ u K3(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu)|].
intros w Ew Hw;exact(Walk _ _ w K4(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ u w Ew))(YI _ _ _ _ Ew Mu)Hw).
Qed.
End QevF.
Module QevG.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 Qnv Qxq QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ QjS Qdx Qcg Qff QHI QIO QlB QrP QsJ.
Import QrP QsJ Qnv QhT Qsp QGP QKa QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM Qca.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM Qdjv QJe.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 Qnv Qxq QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qso Qwq QsZ.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QAk QBO Qgr Qhv QeW QcJ QoX Qsm QzJ QkV QY QN QEG QE7 QGh QaH Qay.
Import QJ FrameIterationWork.
Import QGY QaP Qzk Qfl Qa2 QFR QGU QHQ QjS Qdx Qcg Qff QHI QIO QlB QrP QsJ.
Import QrP QsJ Qnv QhT Qsp QGP QKa QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM Qca.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 Qev5 QevF.
  Definition ready_ops:list mlstring:=Eval vm_compute in List.app set_ops[strlit "op_selfdestruct"].
Definition table_names:list mlstring:=Eval vm_compute in List.app reader_names ready_ops.
Definition copy_row:YbJ:=(strlit "memcpy",([top;top;top],QdVN.copy)).
Definition zero_row:YbJ:=(strlit "memzero",([top;top],QdVN.zero)).
Lemma memory_rows_hold {F} root(start:state 64 F):List.Forall(Ybs lean_rate root start) [copy_row;zero_row].
Proof.
constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs At M H L S R.
pose proof(QdVN.YZS F ps body sh D)as Q.
vm_compute in D;injection D as<- <- <-.
refine(YoA lean_rate _ _ _ _ M H _);[vm_compute;reflexivity|].
intros r t k;exact(Q s r t k M).
- intros ps body sh D s vs At M H L S R.
pose proof(QdVN.zero_bound F ps body sh D)as Q.
vm_compute in D;injection D as<- <- <-.
refine(YoA lean_rate _ _ _ _ M H _);[vm_compute;reflexivity|].
intros r t k;exact(Q s r t k M).
Qed.
Definition read_set_plan:=Eval vm_compute in List.app((strlit "extend_memory",[top])::(strlit "stack_push",[top])::(strlit "emit_transfer_log",[top;top;top])::(strlit "set_retdata",[top;(0,0)])::(strlit "warm_after_charge",[top;top])::call_plan) (List.map(fun f=>(f,[]:list rng))reader_names).
Definition read_set_table T X P:=fold_live lean_rate T X P 200 read_set_plan(copy_row::zero_row::code_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition read_set_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_set_table T X P in List.map(fun f=>(f,([],plain_fee R f)))table_names).
Print read_set_rows.
Lemma read_set_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_set_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))table_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row R(fst a) (snd(snd a))))read_set_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma code_row_sites {F}(root:prog 64)(start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) ->Q7c.YkI root start -> (forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->Ybs lean_rate root start code_row.
Proof.
intros Given Pre Hot St Here ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code).
{ assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
cbn[fst code_row]in D;rewrite D0 in D;injection D as _<- _;reflexivity. }
refine(code_row_alive body s _ _ _ _ _ ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
- rewrite Eb in At|- *;intros u Au;exact(St _ s u(or_introl eq_refl)At Au).
- intros e Ae;exact(Here e(reached_trans _ _ _ _ _ _ At Ae)).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_set_table_hold:slab_reads root start ->Q7c.YkI root start -> (forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->List.Forall(Ybs lean_rate root start) (read_set_table T op_loops P).
Proof.
intros Rd St Hcode;unfold read_set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
pose proof(memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
constructor;[exact(code_row_sites root start Given Pre Hot St Hcode)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem read_set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) -> (forall f,List.In f table_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z/\Q7c.YkI(bodyof f)z/\(forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e)) ->List.Forall(Ybs lean_rate root start)read_set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)read_set_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(Yc8 f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s/\Q7c.YkI body s/\(forall e,reached body s(Yh guestFn_get_code)e ->code_here e))by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(YaW body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate body s(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM QdYL.witness_rate body s(Qff.Ybh Qdhu.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
exact(proj1(List.Forall_forall _ _)(read_set_table_hold body s G2 P2 H2(proj1 Rs)(proj1(proj2 Rs))(proj2(proj2 Rs)))(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
  Definition rest_rows:list YbJ:=Eval vm_compute in List.filter(fun a:YbJ=>negb(List.existsb(Ydc(fst a))ready_ops))slab_rows.
Lemma rest_checked:List.forallb(row_in slab_rows)rest_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ybs lean_rate root start)slab_rows ->List.Forall(Ybs lean_rate root start)rest_rows.
Proof.
intro All;apply List.Forall_forall;intros a I;exact(proj1(List.Forall_forall _ _)All a(row_in_in _ _(proj1(List.forallb_forall _ _)rest_checked a I))).
Qed.
  Definition open_rows:list YbJ:=Eval vm_compute in List.app read_set_rows rest_rows.
Lemma open_rows_split:open_rows=List.app read_set_rows rest_rows.
Proof. vm_compute;reflexivity. Qed.
Print open_rows.
End QevG.
Module QevH.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QcO QBL QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP Qdjm.
Import QiA QlQ QyD Qdjm.
Import QdjX Qdjr Qdjs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjt Qdjv Qdjy Qev5 QevE QevG.
  Definition fine_ranges:list rng:=Eval vm_compute in List.app[(96,159);(160,164);(165,239);(241,241);(242,242);(243,243);(244,244);(254,2^64-1)] (List.map(fun k=>(N.of_nat k,N.of_nat k)) (List.app(List.seq 0 84) (List.app(List.seq 86 10) (List.seq 246 8)))).
  Definition transient_mid T X P:=fold_live lean_rate T X P 200[(strlit "op_tstore",[]:list rng)] (low_mid T X P).
Definition low_mid_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(List.app open_rows(transient_mid T X P)))fine_ranges.
Definition low_mid_flat_of:=match low_mid_most with Some n=>n|None=>0 end.
Definition low_mid_flat:=Eval vm_compute in low_mid_flat_of.
Print low_mid_flat.
Lemma low_mid_checked:YdF low_mid_most low_mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_high_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(low_high T X P))split_all.
Definition low_high_flat_of:=match low_high_most with Some n=>n|None=>0 end.
Definition low_high_flat:=Eval vm_compute in low_high_flat_of.
Print low_high_flat.
Definition low_select R:=lwalk lean_rate(op_rows more_extras)op_loops[]R 200[]Yex.
Definition low_select_flat_of:=match low_select[(dispatch_name,([top],low_high_flat))]with Some n=>n|None=>0 end.
Definition low_select_flat:=Eval vm_compute in low_select_flat_of.
Print low_select_flat.
Definition low_exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=few_paid(op_rows more_extras)X in lwalk lean_rate T X P(low_exit T X P)200[]Ybo.
Definition low_exit_flat_of:=match low_exit_quote with Some n=>n|None=>0 end.
Definition low_exit_flat:=Eval vm_compute in low_exit_flat_of.
Print low_exit_flat.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Lemma transient_mid_hold:List.Forall(Ybs lean_rate root start) (transient_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
unfold transient_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_mid_hold root start Given Pre Hot)].
Qed.
End Alive.
End QevH.
Module QevI.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM QaF Qab.
Import QbS QrF.
Import Qcm Qcz Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qao Qay.
Import QJ Qbc QbS FrameIterationWork Qcm QlP.
Import QaP Qzk Qfl QwT Qa2 QjS Qjq Qdx Qcz Qcg Qff QlB.
Import QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qao Qay QbM Qbc Qgz QlP QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QwT QjS Qfl QrF QBT QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import QaF FrameIterationWork Qcm Qab.
Import QlB QyD Qdjt QevH QdjX Qdjr Qdjs Qev5.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QevE QevG.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk op_rows op_loops Yel YfW fold_live grow.
  Definition low_quick_price:=Eval vm_compute in 139+low_mid_flat.
Definition low_cleanup_price:=Eval vm_compute in 31+low_exit_flat.
Definition low_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+low_exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
  Hypothesis Calls:List.Forall(Ybs lean_rate root start)open_rows.
Let skip:=[84;85;240;245].
Lemma low_ranges:List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)fine_ranges))Ykdg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a fine_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher low_mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ low_mid_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (proj2(List.Forall_app _ _ _) (conj Calls(transient_mid_hold root start Given Pre Hot)))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem low_opcodes s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->has_heap t/\room t<=room s/\ (k+lean_rate*room t<=low_quick_price+lean_rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Proof.
intros At M Heap Run W.
destruct(YdS _ s t None YYS M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof low_ranges as All.
destruct(classic(YbS s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(Ym9 s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybp(YaZ s)pc)in*;set(entry:=Ya2 at_call(w2w b))in*.
destruct(YhL at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YMb YA 3 _ _ YW8(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YdS _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Y1v Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdh b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
pose proof(Yk6 root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yjn root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yc8 y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya2 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdp a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change low_quick_price with(139+low_mid_flat);lia.
Qed.
End Round.
End QevI.
Module QevJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT QU Qav Qap QzY QDV QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qad QrE Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY QKi Qaa QaI QcLZ QAu QlI QbSV QzY QcLa QaF QIk Qb1 Qar Qb2 Qg7 QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX Qnu QZP Q0V.
Import QIF QrE Q0B Q0A QZO QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qft Qah Qpf QDV QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qg7 Qar Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import Qav Q0n QcMS QlI QAu QKE.
Open Scope N_scope.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX Qnu QZP Q0V.
Import QIF QrE Q0B Q0A QZO Qav QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qft Qah Qpf QDV QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qg7 Qar Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qb1 QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import QkF Qat Qux QdE QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI QU Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar QkF Qat Qux QdE QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Import QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qad Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU Qas.
Import FrameIterationWork.
Import Qa3 Qar Qiq QmW Qkh QaF QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY QdU Qng Qaw Qb1 Qah Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn Qah QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QCC QQv QSk.
Open Scope N_scope.
Import QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN QTD.
Open Scope N_scope.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap QdE Qah Qac QaG QiZ Qav Qar Qab.
Import extra.
Import Qaw QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT QU Qaa Qap QQ Qhl Qbu Qab QN Qat QaT Qad QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYN Qas QU Qaw Qee Qah QdE QQ QbF Qbu Qac Qai QJ Qab Qaj QY QN QG Qar QVT QbWT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYN Qas QT QU Qaa Qap QaG QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT QU Qee Qaa Qah QQ Qbu Qac Qai QJ Qab Qaj QY QN QG QdU Qar Qad QVT QbWT QbWj.
Import Parameters.
Import SourceSemantics.
Import extra.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX Qnu QZP Q0V.
Import QIF QrE Q0B Q0A QZO Qav QzY QUq QYe QXG QZw QWj QIk Q0b Q1l QO0 Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qb1 Qsv Qa7 QkF QiM Qat QHf Qb2 QT QU QdM QaF QbJ Qft Qah Qpf QDV QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qg7 Qar Qas QWb Qaa Qap QQ Qaq QJ QyE QoQ QN QG Qad QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qb1 QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import QkF Qat Qux QdE QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI QU Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar QkF Qat Qux QdE QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qb1 QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import QkF Qat Qux QdE QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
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
Import Qb1 QaF Qap Qah Qfp QrE QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qb1 QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import QkF Qat Qux QdE QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qad Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI QU Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar QkF Qat Qux QdE QiM QtI Qb1 QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo QlI QAu Qav QMw QCC.
Import Parameters SourceSemantics.
Import Qb1 QaF Qap Qah Qfp QrE QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qdjz Qdjx QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qb1 QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import QkF Qat Qux QdE QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp QbYs.
Import Qhl QaT Q0Q QR6 QwK QHf QU QDV QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX Qnu QZP QIF Qb1 Qap QrE Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qaa QzY QbJ Qft Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG QIk Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI QU Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK Qar QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu Qav QMw Qb1 QaF Qap Qah Qfp QrE QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap Qaa QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qaa Qaq Qac QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 Qad Qar SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QzE QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH Qb1 QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas Qb2 QU QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qad Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI.
Import QU.
Import Qa3 Qiq QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qaw Qb1 Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import QkF Qat Qux QdE QiM QtY QtI Qft Qb2 Qg7 QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m Qaw QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo QbYy QEF QbcH QL7 QbYx Qfp QbYs.
Import Qhl QaT Q0Q QR6 QwK QHf QU QDV QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX Qnu QZP QIF Qb1 Qap QrE Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas Qb2 QT Qav QdM QaF Qaa QzY QbJ Qft Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG QIk Qg7 Qar Qad QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF Qbl QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi QzG.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM Qbl QgI Qra QD9 QDQ Qft Qpf QFd QyE QEI Qg7.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qb2 Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 Qn4 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qug Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 QaI QU Qa3 Qiq QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil Qaa QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qaw Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qsu Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK Qar QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo QlI QAu Qav QMw Qb1 QaF Qap Qah Qfp QrE QQ QbF Qac Qai QJ Qaj QQz QY QN QG Qad QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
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
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 Qb2 QFd QEI Qg7 QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QzG Qft QcWC QyE Qsv Qad Q0m Qaw QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM Qbl QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf QU Q8V Qfp QrE Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno QhH Qb1 Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ Qk4 QY Qi4 QT QuQ QrQ QfL.
Import QdE Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK Qar.
Import Qaq Qy3 QcOa Qzi Q0f Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QuF QtI QyF QLQ QAO Qav QlM Q76 Qsz Quo QKE QEm Qdk1 Qdjz.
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
Import Qzv QE4 Qdl Qas QT QU Qaw QaF Qah QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import Qdl Qas Qb2 QdM QaF QbJ Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ Qaw Qah QU QT.
Import Qap Qbu Qaj QcK Qqv Qoj Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qaa Qad Qzv QrE Qsz QKE QMw QdcJ QdcK Qca.
Import extra.
Import QdcL QdcJ Qdjz Qdk0 QVT.
Import QbWT QKE QSk Qdk0 Qdk1 Qdk5 Qdk6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QCC QdcN QTD Qdk7 QevD Q7c Qu0 Quv QtY Qf1 Qoj.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QevE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation extb:=(Yh guestFn_ext_code_of).
Local Abbreviation costb:=(Yh guestFn_calculate_delegation_cost).
Local Abbreviation code_here:=QevF.code_here.
Local Abbreviation set_call:=(YjC YlJu).
Definition ready_codes {F} root(s:state 64 F):Prop:=forall e,reached root s getc e ->code_here e.
Theorem code_tables input ctxt s0 k(ex e:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start extb ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YIq ex bs pl rows n bo arr tx log builder msg fence first ->reached extb ex getc e ->lower<=clock e ->code_here e.
Proof.
intros D start At U P(target&Sponge&Order&Ready&Addr&Target)Rg Time.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
assert(Sh:exists q,extb=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q/\ exists r2 p2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2 p2/\get_mark extb=false/\get_mark q=false/\excludes_site get_mark YBL p2=true)by(eexists;split;[reflexivity|do 2 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]]).
destruct Sh as(q&Sh&r2&p2&Shq&K1&K2&X2).
rewrite Sh in At,Rg,K1.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(QhE.step_call _ _ _ _ _ _ get_mark _ e K1 get_self Rg)as[(b&ls&rt&En&In)|(b&ls&rt&v1&z&En&Body&_&_&In)];pose proof(Qca.entry_body ex _ _ _ _ _(proj1 Mx)En)as Eb;change(bodyof(strlit "get_account"))with(Yh guestFn_get_account)in Eb;subst b.
{ exfalso.
assert(X:excludes_site get_mark YBL(Yh guestFn_get_account)=true)by(vm_compute;reflexivity).
pose proof(Qav.YaR _ _ get_closed _ _ _ _(proj1 Mx:code(set_locals ls(dec_clock ex))=Yi)X In)as No;vm_compute in No;discriminate No. }
set(en:=set_locals ls(dec_clock ex))in*.
assert(Aen:Ya en(strlit "addr")target).
{ pose proof En as(vs&Av&L&_);cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L];reflexivity. }
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_root _ ex)(conj eq_refl eq_refl:YJ(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]q)(strlit "get_account")[Var Local(strlit "addr")])En)as Rin.
pose proof(Yas _ _ _ _ In)as Tz.
assert(Low:lower<=clock z)by(change(clock e<=clock z)in Tz;lia).
pose proof(Yfg ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready)as(Rm&Cache&Idx).
pose proof(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Rin)U P Low Sponge Rm Cache Idx Order Aen(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as ReadyZ.
set(m:=set_var _ _ _)in*.
pose proof(Yfg z m _ _ _ _ _ _ _ _ _ _ _ _ eq_refl ReadyZ)as I1.
assert(Mm:mapped m)by exact(YI _ _ _ _ Body(Mx:mapped en)).
rewrite Shq in In,K2.
destruct(QhE.step_call _ _ _ _ _ _ get_mark _ e K2 get_self In)as[(b&ls2&rt2&En2&In2)|(b&ls2&rt2&v2&z2&En2&Body2&_&_&In2)].
2:{ exfalso.
assert(Cm:code(set_var(strlit "c")v2(set_locals(locals m)z2))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body2)(proj1 Mm)).
pose proof(Qav.YaR _ _ get_closed _ _ _ _ Cm X2 In2)as No;vm_compute in No;discriminate No. }
pose proof(Qca.entry_body m _ _ _ _ _(proj1 Mm)En2)as Eb;change(bodyof(strlit "get_code"))with getc in Eb;subst b.
set(en2:=set_locals ls2(dec_clock m))in*.
assert(e=en2)as ->by exact(Yor getc en2 e(proj2 own_checked)ltac:(vm_compute;reflexivity)(proj1 Mm)In2).
pose proof(Yfg m en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I1)as(Rm2&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact Rm2.
Qed.
Theorem cost_tables input ctxt s0 k(ex e:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start costb ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YIq ex bs pl rows n bo arr tx log builder msg fence first ->reached costb ex getc e ->lower<=clock e ->code_here e.
Proof.
intros D start At U P Seed Rg Time.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
assert(Sh:exists sh q,costb=panLang.DecCall(strlit "code")sh(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]q/\get_mark costb=false/\excludes_site get_mark YBL q=true)by(do 2 eexists;split;[reflexivity|vm_compute;repeat split;reflexivity]).
destruct Sh as(sh&q&Sh&K1&X2).
rewrite Sh in At,Rg,K1.
destruct(QhE.step_call _ _ _ _ _ _ get_mark _ e K1 get_self Rg)as[(b&ls&rt&En&In)|(b&ls&rt&v1&z&En&Body&_&_&In)].
2:{ exfalso.
assert(Cm:code(set_var(strlit "code")v1(set_locals(locals ex)z))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 Mx)).
pose proof(Qav.YaR _ _ get_closed _ _ _ _ Cm X2 In)as No;vm_compute in No;discriminate No. }
pose proof(Qca.entry_body ex _ _ _ _ _(proj1 Mx)En)as Eb;change(bodyof(strlit "ext_code_of"))with extb in Eb;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_root _ ex)(conj eq_refl eq_refl:YJ(DecCall(strlit "code")sh(strlit "ext_code_of")[Var Local(strlit "addr")]q)(strlit "ext_code_of")[Var Local(strlit "addr")])En)as Rin.
refine(code_tables input ctxt s0 k(set_locals ls(dec_clock ex))e lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Rin)U P _ In Time).
pose proof Seed as(key&Floor&Order&Ix&A&Look).
exact(Yi4A ex bs pl rows n bo arr tx log builder msg fence first(strlit "addr")key _ ls rt Mx Floor Order Ix A Look En).
Qed.
Lemma codes_from_prefix mark(root target:prog 64)(h:S):code h=Yi ->root_ok root=true ->prefix_target mark[]root=Some target ->excludes_site set_call(fun _=>true)target=true -> (forall c x f args b ls rt e,reached(before_mark mark root)h c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->reached root h b(set_locals ls(dec_clock x)) -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached b(set_locals ls(dec_clock x))getc e ->code_here e) ->ready_codes root h.
Proof.
intros C Ok T X All e Rd;apply andb_true_iff in Ok as[Ok1 Ok2].
destruct(Yh9 get_mark YlJx YBL get_closed root h _ e C Ok2 Rd get_self)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;auto).
assert(Inn:List.In f YlJu)by(destruct Kind as[->| ->];cbn;tauto).
destruct(YlIP _ _ _ T _ _ _ _ _ L Here)as[(c' &A1&A2&_)|(v&Lv)].
- refine(All c' x f args b ls rt e A1 A2 En _ Kind In).
exact(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En).
- exfalso;pose proof(YUb set_call set_call _(YUc set_call set_call _ _ _ _ X Lv))as No.
rewrite(YrK YlJu _ _ _ Here ltac:(apply existsb_exists;exists f;split;[exact Inn|apply bool_decide_spec;reflexivity]))in No;discriminate No.
Qed.
Theorem light_codes {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Ygd op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=244 \/op=250) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->ready_codes(Yh(Ygd op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Ygd op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(YlIZ input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct YlJy as(O1&O2&O3&O4);destruct set_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target YgI[](Yh(Ygd op))=Some t/\excludes_site set_call(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
assert(Ok:root_ok(Yh(Ygd op))=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(codes_from_prefix YgI _ t h(proj1 Mh)Ok T X _).
intros c x f args b ls rt e At Here En Rb Kind In.
pose proof(path_mapped _ _ _ _ Mh Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Root Rb)as Ab.
assert(Tx:lower<=clock x)by(pose proof(Late _ _ Rb)as Q;change(lower<=clock x-1)in Q;lia).
pose proof(Late _ _(reached_trans _ _ _ _ _ _ Rb In))as Te.
assert(Bd:b=bodyof f).
{ exact(Qca.entry_body x _ _ _ _ _(proj1 Mb:code x=Yi)En). }
destruct Kind as[->| ->].
- change(bodyof(strlit "ext_code_of"))with extb in Bd;subst b.
refine(code_tables input ctxt s0 k _ e lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te).
exact(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Here En).
- change(bodyof(strlit "calculate_delegation_cost"))with costb in Bd;subst b.
refine(cost_tables input ctxt s0 k _ e lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te).
exact(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Here En).
Qed.
Theorem paid_codes {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yj h=Yj s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->ready_codes(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Late:forall q v,reached(Yh(Yax op))h q v ->lower<=clock v).
{ intros q v R;destruct(evaluate(q,v))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit R)Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
pose proof Lay as(Floor&Order&Ind&Handles).
pose proof(proj1 Ind)as RM.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
pose proof(Ykkp input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct YlJy as(O1&O2&O3&O4);destruct set_targets as(T1&T2&T3&T4).
assert(Tg:exists t,prefix_target Yb8[](Yh(Yax op))=Some t/\excludes_site set_call(fun _=>true)t=true)by(destruct Op as[->| ->];assumption).
assert(Ok:root_ok(Yh(Yax op))=true)by(destruct Op as[->| ->];assumption).
destruct Tg as(t&T&X).
refine(codes_from_prefix Yb8 _ t h(proj1 Mh)Ok T X _).
intros c x f args b ls rt e At Here En Rb Kind In.
pose proof(path_mapped _ _ _ _ Mh Rb)as Mb.
pose proof(reached_trans _ _ _ _ _ _ Root Rb)as Ab.
assert(Tx:lower<=clock x)by(pose proof(Late _ _ Rb)as Q;change(lower<=clock x-1)in Q;lia).
pose proof(Late _ _(reached_trans _ _ _ _ _ _ Rb In))as Te.
assert(Bd:b=bodyof f).
{ exact(Qca.entry_body x _ _ _ _ _(proj1 Mb:code x=Yi)En). }
destruct Kind as[->| ->].
- change(bodyof(strlit "ext_code_of"))with extb in Bd;subst b.
refine(code_tables input ctxt s0 k _ e lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te).
exact(YT8 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_introl eq_refl)Here En).
- change(bodyof(strlit "calculate_delegation_cost"))with costb in Bd;subst b.
refine(cost_tables input ctxt s0 k _ e lower bs pl rows n bo arr tx log builder msg fence first D Ab U P _ In Te).
exact(YT8 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first c _ args _ ls rt D U P Op Mh Fr Floor Order J Cbk Root At Tx(or_intror eq_refl)Here En).
Qed.
Theorem reader_codes_here body input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reader_code body ->warm_code body ->sets_scope body=true ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s body h ->Yj h=Yj s ->ready_codes body h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Code Warm Ok Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yj h=Yj x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YjR h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Ygw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Ykf x h Eh Core0))as Handles.
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime(Ykf x s Begin Core0)))as(Floor&KeyOrder&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(YgQ x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(YoN s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yem x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
apply andb_true_iff in Ok as(OkW&OkG).
intros v Rd.
destruct(Yh9 get_mark ext_only YBL get_closed body h _ v(proj1 Mh)OkG Rd get_self)as(f&c&y&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
destruct(reader_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body start lower c y(strlit "ext_code_of")args M(Yaa _ _ _ D)U Prior Rh(fun p w At=>Late p w(reached_trans _ _ _ _ _ _ Rh At))Code Fi L Here ltac:(cbn;auto))as(Fy&Ay& ->).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
set(en:=set_locals ls(dec_clock y))in*.
assert(Fe:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb en)by exact(fine_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y en eq_refl Fy).
destruct Fe as((a&bb& (_&_&_& (Idx&_))) &_).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Qca.entry_body y _ _ _ _ _(proj1 My:code y=Yi)En)as Eb;change(bodyof(strlit "ext_code_of"))with extb in Eb;subst b.
assert(Arg:Ya en(strlit "addr")(ev+n2w 240)%w).
{ pose proof En as(vs&Av&Look&_);cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Ay;rewrite Ay in Av;injection Av as<-.
rewrite(proj1 My)in Look;unfold lookup_code in Look.
assert(F2:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite F2 in Look;(destruct(andb _ _)in Look;[|discriminate Look]);injection Look as<- _;unfold Ya,en;cbn[set_locals locals];reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ Rh(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)Here En))as Ab.
refine(code_tables input ctxt s0 k en v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Ab U Prior _ In _).
+exists(ev+n2w 240)%w;exact(conj Floor(conj KeyOrder(conj Idx(conj Arg(or_introl Range))))).
+exact(Late _ _(reached_trans _ _ _ _ _ _ Ab In)).
Qed.
Definition opcode_codes(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->ready_codes(bodyof f)h).
Lemma light_codes_covered op f k:(op=244 \/op=250) ->bodyof f=Yh(Ygd op) ->opcode_codes f k.
Proof.
intros Op B;unfold opcode_codes,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlK0 input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(light_codes input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Lemma paid_codes_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yax op) ->opcode_codes f k.
Proof.
intros Op B;unfold opcode_codes,opcode_place;rewrite B.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&_).
destruct(YlK0 input ctxt s0 r 1 x s bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin)as(ow&u&ev&rec&Run&Low&Ms&Fr&Gap&Ex&Arena&Lay&Links&W1&W2).
{ intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia. }
exact(paid_codes input ctxt s0 r 1 s u h op ev rec bs pl rows n bo arr tx log _ msg fence first D Site Hit U P Run Low Op Eq Ms Fr Gap Ex Arena Lay Links W1 W2).
Qed.
Lemma calls_ready:List.Forall(fun c=>opcode_codes(fst c)(snd c))YMA.
Proof.
repeat constructor;cbn[fst snd].
- apply(paid_codes_covered 241);[now left|vm_compute;reflexivity].
- apply(paid_codes_covered 242);[now right|vm_compute;reflexivity].
- apply(light_codes_covered 244);[now left|vm_compute;reflexivity].
- apply(light_codes_covered 250);[now right|vm_compute;reflexivity].
Qed.
Lemma readers_ready:List.Forall(fun c=>opcode_codes(fst c)(snd c))reader_codes.
Proof.
apply List.Forall_forall;intros c I;destruct(reader_shapes c I)as(Code&_);destruct(warm_shapes c I)as(Warm&Ok).
unfold opcode_codes,opcode_place;refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(reader_codes_here _ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Code Warm Ok Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia.
Qed.
Theorem rounds_call_codes:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c YMA ->forall z,reached YR h(bodyof(fst c))z ->ready_codes(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->ready_codes(bodyof(fst c))h)_ calls_ready)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)(YlK6 _ I))as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Theorem rounds_read_codes:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c reader_codes ->forall z,reached YR h(bodyof(fst c))z ->ready_codes(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->ready_codes(bodyof(fst c))h)_ readers_ready)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)read_checks(f,k)I)as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold Qf1.named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End QevJ.
Module QevK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QSf Qas QT Qav Qap QQ Qaq QJ QN QbdT Qac QY Qab Qaj QcLW QCO QbdS Qah Qai QG QbF.
Import SourceSemantics Parameters.
Import extra.
Import QJg QcLY QKi QcLZ QbSV QcLa QaF QbF.
Import QcM8 Qpf QIF QbSU ReachKey Q1c.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Qav Q0n QcMS QKE.
Open Scope N_scope.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Open Scope N_scope.
Import ListNotations.
Import QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import ffi.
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
Import Qap.
Import SiteTracker.
Import Qf9 Qbu QbJ QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qas.
Import FrameIterationWork.
Import Qa3 QmW Qkh QaF QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QJ Qab QY QdU Qng Qah Qpd QQ Qai QN Qgs QG.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg.
Import panSem.
Import QtX QsG QeW Qmz Qav QcK QkQ Qcl Qcn Qah QQ QgJ.
Import QaF FrameIterationWork Qnn.
Import Qu0 Quv QvX QuX QuO QvT QhE.
Import QtY Qf1 Qoj IRBackCapBuilderShift QPE QiA Qcg Qhf.
Import QdcM QAM Qsz QCC QQv QSk.
Open Scope N_scope.
Import QMw QKE QQv QCC QXN Q0n QcMU QOk QdcN QTD.
Open Scope N_scope.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import Qbu Qap QdE Qah Qac QaG QiZ Qav Qab.
Import extra.
Import Qfa Qgu Qfx QbF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT Qap QQ Qhl Qbu Qab QN Qat QaT Q3n QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa Qas Qgu Qee Qah QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj QY QN QG QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa Qas QT Qap QaG QQ Qbu Qac Qe0 QJ Qab Qaj QN Qat QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qas QT Qee Qah QQ Qbu Qac Qai QJ Qab Qaj QY QN QG QdU QVT.
Import Parameters.
Import SourceSemantics.
Import extra.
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
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG QYI Qll QZX QZP Q0V.
Import QIF Q0B Q0A QZO Qav QUq QYe QXG QZw QWj Q0b Q1l QO0 QCk Qhl Qaj QaT Q0Q QR6 QEF Qra QSr QL7 Qsv Qa7 QkF QiM Qat QHf QT QdM QaF QbJ Qah QQX Qpf QbF Qbu Qac Qai Qab QX7 QlZ Q09 Qfb QY Qas QWb Qap QQ Qaq QJ QyE QoQ QN QG QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m QyF.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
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
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qaj Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qap.
Import SiteTracker Qf9 QdH Qcs QaX.
Import QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qdl Qas.
Import QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai.
Import QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Qsz Quo Qav QMw QCC.
Import Parameters SourceSemantics.
Import QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qdjz Qdjx QJe Qd3 Qcs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx.
Import QCk Qhl QaT Q0Q QR6 QwK QHf QQX QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas QT Qav QdM QaF QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal QY.
Import Qfx Qgu Qaq Qac Qfa QaF.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QEg QEr QZE QQ QFE Qk2 Qav Qf9 Qca Qe0.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QpG Qno Qdl QhH QdM Qap QbJ Qbu QhV QoY Qd3 Qqv Qll QrK QrJ QrB QrO QvC Qk4 Qfb QkK.
Import QuQ QrQ.
Import QfL QdE QhE Qf1 QkQ Qv9 QrG Qoo Qlp QfJ Qol.
Import BBCopy.
Import QY Qab Qq1 QoF QqG Qoz.
Import Qas QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qi4 QcG QN QG Qa2.
Import QpX Qo7 QcJ QfI QqC Qn8 Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO.
Import Qap.
Import SiteTracker.
Import Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6.
Import Qa3 QmW Qkh QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ.
Import QT Qca Qil QiK QaG QnN QmD Qn2 QbF QaH Qac QmV QjF Qna QY Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz.
Import QcK QkQ Qcl Qcn QgJ Qnn Qu0 Quv QvX QuX QuO.
Import QvT IRBackCapBuilderShift Qf1 QhE.
Import Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import QkF Qat Qux QdE QiM QtY QtI QyF QAO QxZ QPL Qav QlM Quo QEm.
Import Parameters.
Import Parameters SourceSemantics.
Import QD9 QFd QEI QcWF QdNO.
Import Qra Q18 QcWC Qsv QdU Q0m QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QcRe QcTz QcOs QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi Q8V Q91 QcRM QcW2 Q1j QcW5 Qru Q4P Qy3 QcOa Qzi Q0f Qoj QcK QdMo QdMr QdN0 QkQ Qf1 QhE QdMl QdN8 QdNS QdNT QDQ Qkm QjJ Qe0 QtI QlM Q76 Quo Qfa QbYy QEF QbcH QL7 QbYx Qfp Qfx.
Import QCk Qhl QaT Q0Q QR6 QwK QHf QQX QX7 QlZ Q09 Qfb.
Import QoQ QWb QSf Qa7 QaG Qah QYI Qll QZX QZP QIF Qap Q0B Q0A QkF QZO QO0 QbYv QbYw Q0V Qas QT Qav QdM QaF QbJ Qpf QQ QbF Qbu Qac QUq Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE QY QN QG QiM Qat Q0b Q1l QC0 QQ0 Q1i QXf QTK QPE Q1o Q1n Q1m.
Import QLQ QuF QaM SiteTracker QJg QOk Qsz QYH QXF QSU Qdl QKi.
Import QSr QAO QKE QyF.
Import byte.
Import QE4 QDe QAC QpI Qdx QAL Qwz Qby QGk QGl QDs QGL Qy3 QlZ QIC QID QIz QIK Qoj QD3 QFj QH8 Qxd QCp Qaq QoQ Qsv Qzv.
Import QCi QJu MessageFields.
Import Qa7 QFf Qyi QIU QFY QyV QHw QC1 QHr QJj Qw7 Qzi QJC QjJ QS4 QiZ QK4 QaM QgI Qra QD9 QDQ Qpf QFd QyE QEI.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QpG Qno QoY Qqv Qll QrK QrJ QrB QrO QvC Qk4 QuQ QrQ QfL Qv9 QrG Qoo Qlp Qol Qq1 QoF QqG Qoz Qqt QnZ Qlj Qne QhK QgQ Qn6 QqK QpB Qi4 QpX Qo7 QqC Qn8 QnK Qoi QoJ Qq6 QiV Qf9 QdH Qcs QaX QhD Qjc QcG Qke QcJ Qh4 Qrs QhO Qqc Qp7 Qp5 Qp6 Qa3 QmW Qkh QfW Ql5 QfY Qa2 QoP Qbp QaP Qjv QhH QgZ QT Qca Qil QiK QaG QnN QmD Qn2 QaH QmV QjF Qna Qng Qpd Qgs.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qrn Qrt Qrk Qqg QtX QsG QeW Qmz QcK QkQ Qcl Qcn QgJ.
Import Qnn Qu0 Quv QvX QuO QvT IRBackCapBuilderShift.
Import Qf1 QhE Qvc Qas.
Import QdM FrameIterationWork QbJ Qbu QhV.
Import Qab Qvk Qru QfI QfJ Qfb Qpn QdU QkK QkF Qat Qux QdE QiM QtI QuF Qkm QuX QtY.
Import QAM QxZ QRW QlM Quo Qav QMw QaF Qap Qah Qfp QQ QbF Qac Qai QJ Qaj QQz QY QN QG QYd Qdl Qw7 QWL QC0 QQv QCC Qsz.
Import SiteTracker.
Import QSk Qd3 Qcs5 QEm Qdgv Qdjz Qdk0 Qdjx QJe QLQ QAO.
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
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QD9 QFd QEI QcWF QdNO.
Import QSr QL7 Qa7.
Import Qra Q18 QcWC QyE Qsv Q0m QaM QgV QcRg QSI Q75 Q7n Q4t QcRZ QcRR QcTw QcTx.
Import QcW0 QWa QcN1 QbF QcRe QcTz QcOs Qat QcW1 QdMi QdMh QdMd QdMe QdMb QdMW QdMg QdMf Q8U QiM QcTy QcOg QcOt Q8j Q7K QyV QdMj QdMk QXZ Qyi QEF QHf Q8V Qfp Qpf Q91 QcRM QcW2 Q1j QcW5 QlZ Q4P QpG Qno QhH Qa3 Qap QaG Qbp QaP QaH Qac QoY Qaj Qqv Qll QrK QrJ QrB QrO QvC QhK QgQ Qk4 QY Qi4 QT QuQ QrQ QfL.
Import QdE Qv9 Qvc.
Import Qdl Qas QdM QaF FrameIterationWork QbJ Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn QN QG QdU QkK.
Import Qaq Qy3 QcOa Qzi Q0f Qoj SiteTracker QcK QdMo QdMr QdN0 QkQ Qf1 QhE.
Import QdMl QdN8 QdNS QdNT QTK QkF QDQ Qkm QjJ Qe0 QuF QtI QyF QLQ QAO Qav QlM Q76 Qsz Quo QKE QEm Qdk1 Qdjz.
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
Import Qzv QE4 Qdl Qas QT QaF Qah QQ Qac Qai QJ Qaj Qll QDe QY QN SiteTracker QG.
Import QCp Qab QAC QpG Qqv QpI Qdx Qav Qaq QbF Qf1 QAL.
Import SourceSemantics.
Import extra.
Import QhE QpG.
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
Import Qdl Qas QdM QaF QbJ Qpf Qac Qai QJ QcVU QcVW Qll QcVd QDe QN Qat QG.
Import Qab QpG QpI Qdx Qav Qaq QbF SiteTracker QY QQ Qah QT.
Import QAC Qap Qbu Qaj QcK Qqv Qoj Qf1 QAL QdLP.
Import SourceSemantics.
Import QhE QdLQ QdLR QdLS.
Import Parameters.
Import Qzv Qsz QKE QMw QdcJ QdcK QbYq Qca.
Import extra.
Import QdcL QdcJ Qdjz Qdk0 QVT.
Import QKE QSk Qdk0 Qdk1 QFr Qdk5 Qdk6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QCC QdcN QTD Qdk7 Q7c Qu0 Quv QtY Qf1 Qoj.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QevE.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation getc:=(Yh guestFn_get_code).
Local Abbreviation warmb:=(Yh guestFn_warm_address).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation wa:=(strlit "warm_address").
Example destruct_scope:excludes_site warm_mark(fun f=>YlJw f||warm_safe f)opcode=true/\excludes_site get_mark YBL opcode=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Reach.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Local Abbreviation good:=(fine h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb).
Theorem destruct_warm_site c y args:mapped h ->good h ->lreach opcode h c y ->YJ c wa args ->good y.
Proof.
intros Mh Fi At Here.
Local Ltac away:=vm_compute;reflexivity.
Local Ltac phrase L F A Here u F' L' A':=lazymatch type of F with fine ?h ?root ?stack ?ev ?rec ?tail ?l ?bs ?pl ?rows ?n ?bo ?arr ?tx ?log ?builder ?msg ?fence ?first ?ws ?item ?kb _=>lazymatch type of L with lreach _ _(Seq ?p ?q) ?s=>lazymatch type of A with lreach _ _ ?c ?y=>lazymatch goal with Mh:mapped h|-_=>lazymatch type of Here with YJ _ ?g ?args=>let Ck:=fresh in let No:=fresh in assert(Ck:Yeo(effect_function YcN 3)p=true)by(away);assert(No:hasc g p=false)by(away);destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh p q s c y g args Ck No L F A Here)as(u&_&F' &L' &A')end end end end end.
pose proof(lr0 opcode h)as L0.
cbn[Yh guestFn_op_selfdestruct body]in At,L0.
phrase L0 Fi At Here u1 F1 L1 A1.
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y wa args L1 F1 A1 Here ltac:(away)ltac:(away))as(v2&z2&_&F2&L2&A2).
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y wa args L2 F2 A2 Here ltac:(away))as(v3&z3&F3&_&L3&A3).
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y wa args L3 F3 A3 Here ltac:(away)ltac:(away))as(v4&z4&_&F4&L4&A4).
cbv zeta in F4,L4,A4.
destruct(lreach_first _ _ _ _ A4)as[(-> & ->)|(p5&u5&St&A5)];[contradiction Here|].
pose proof(lrs _ _ _ _ _ _ L4 St)as L5.
destruct(QbTu.dec_child _ _ _ _ _ _ _ St)as(-> &v5&_& ->);clear St.
lazymatch type of F4 with fine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?w4=>pose proof(fine_frame h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb w4(set_var(strlit "gas_cost")v5 w4)eq_refl F4)as F5 end.
phrase L5 F5 A5 Here u6 F6 L6 A6.
phrase L6 F6 A6 Here u7 F7 L7 A7.
destruct(tseq _ h _ _ u7 c y L7 A7)as[(-> & ->)|[In|(u&_&_&A8)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ A8 Here ltac:(away))].
destruct(tif _ u7 _ _ _ u7 c y(lr0 _ _)In)as[(-> & ->)|(w&_&_&At9)];[contradiction Here|].
destruct(negb _);[destruct(QCJ.call_leaf _ _ _ _ _ At9)as(_& ->);exact F7|exfalso;exact(Yfj _ _ _ _ _ _ At9 Here eq_refl)].
Qed.
End Reach.
Theorem destruct_sets_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkL start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reached QG.entry_call start Yz s ->Yj s=Yj x ->reached Yz s opcode h ->Yj h=Yj s ->YkI opcode h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yj h=Yj x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaC x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(YfR x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Ygt start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yib x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YjR s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YjR h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Ygw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Ykf x h Eh Core0))as Handles.
pose proof(Yi2 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime(Ykf x s Begin Core0)))as(Floor&KeyOrder&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(YgQ x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(YoN s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yem x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
intros d v u[->| ->]Rd Ru.
- exfalso;pose proof(Qav.YaR _ _ get_closed _ _ _ _(proj1 Mh:code h=Yi)(proj2 destruct_scope)Rd)as No;vm_compute in No;discriminate No.
- destruct(Yh9 warm_mark YlJw warm_safe warm_closed_all opcode h _ v(proj1 Mh)(proj1 destruct_scope)Rd(proj1 warm_self))as(f&c&y&args&b&ls&rt&N&L&Here&En&In).
apply bool_decide_spec in N;subst f.
pose proof(destruct_warm_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb c y args Mh Fi L Here)as Fy.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ L))as My.
pose proof(Qca.entry_body y _ _ _ _ _(proj1 My:code y=Yi)En)as Eb;change(bodyof(strlit "warm_address"))with warmb in Eb;subst b.
destruct Fy as((a&bb& (_&_& (St&RM&_&Child) &_)) &_).
assert(v=set_locals ls(dec_clock y))as ->by exact(Yor warmb _ v(proj2 warm_self)(proj1 warm_self)(proj1 My:code(set_locals ls(dec_clock y))=Yi)In).
exact(warm_link_sets(set_locals ls(dec_clock y))u ev bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first My(proj1 St)Child(entry_tables y ls _ _ _ _ _ _ _ _ _ _ _ _ RM)Ru).
Qed.
Definition destruct_codes:list(funname*N):=[(strlit "op_selfdestruct",255)].
Lemma destruct_code_in a:List.In a destruct_codes ->List.In a YFw.
Proof. cbn;tauto. Qed.
Lemma destruct_ready:List.Forall(fun c=>YlK3(fst c)(snd c))destruct_codes.
Proof.
constructor;[|constructor];cbn[fst snd].
assert(B:bodyof(strlit "op_selfdestruct")=opcode)by(vm_compute;reflexivity).
unfold YlK3,opcode_place;rewrite B;refine(Ya8 _ _ _(Yab _ _ covered_ground_holds YmJ)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(destruct_sets_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia.
Qed.
Theorem rounds_destruct_sets:covered_starts(fun _ _ s0 k=>Yfi 3 s0 k ->forall h,reached QG.entry_call(set_clock k s0)YR h ->forall c,List.In c destruct_codes ->forall z,reached YR h(bodyof(fst c))z ->YkI(bodyof(fst c))z).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yfi 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->YkI(bodyof(fst c))h)_ destruct_ready)as All.
refine(Ya8 _ _ _(Yab _ _ covered_ground_holds(Yab _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h At[f k]I z Rz;cbn[fst]in*.
set(start:=set_clock r s0)in*.
destruct(Yrc start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(Ygh start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
pose proof(proj1(List.forallb_forall _ _)code_checks(f,k)(destruct_code_in _ I))as Ck;cbv zeta beta in Ck;cbn[fst snd]in Ck.
repeat rewrite andb_true_iff in Ck;destruct Ck as((((((Ck&Th) &Ex) &F1) &F2) &F3) &F4).
destruct(YmO[f](YlQ f)(YmW f)Th YR h _ z Ch Ex Rz F4)as(g&c&y&args&b&ls&rt&N&Ac&Here&En&In).
assert(g=f)as ->.
{ unfold Qf1.named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
assert(Cy:code y=Yi)by exact(Ygh h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as ->.
pose proof(proj2(YmM _(bodyof f)(set_locals ls(dec_clock y))(bodyof f)z F1 F2 F3 Cy In(Ysw _ _ F4)))as ->.
destruct(opcode_from_round f k h y c args(bodyof f)ls rt Ck Ch Ac Here En)as(pc&Site&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
  Example destruct_no_code:excludes_site get_mark YBL(bodyof(strlit "op_selfdestruct"))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem rounds_no_code:covered_starts(fun _ _ s0 k=>forall h,reached QG.entry_call(set_clock k s0)YR h ->forall z,reached YR h(bodyof(strlit "op_selfdestruct"))z ->forall e,reached(bodyof(strlit "op_selfdestruct"))z getc e ->False).
Proof.
refine(Ya8 _ _ _ covered_ground_holds).
intros input ctxt s0 k(D&_)h At z Rz e Re.
assert(M:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Rz)as Mz.
pose proof(Qav.YaR _ _ get_closed _ _ _ _(proj1 Mz:code z=Yi)destruct_no_code Re)as No.
vm_compute in No;discriminate No.
Qed.
End QevK.
Module QevL.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ QvJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import QAt Qhf Qoq Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QrL QIL.
Import QBd Qds Qfo Qcg QcO QF2 Qnv Qcl Qcn Qsa Qxq QDg QdjX QdjY QpU Qdjc.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 QjS Qjq Qdx Qcg Qff Qoq.
Import Qnv QhT QrL QGP QeW Qff Qsa QKA QLy QdjX QdjY Qdjh.
Import Qdjc QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import Qdjl.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qcl Qcn Qfl Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qev4.
Import QBd Qnv QyD QevI QlQ Qdjv QXN QdjX Qdjr Qdjs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy QevC Qdk7 QevD Qev5 QevE QevG.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) ->YcM QdYL.witness_rate YR s(Qff.Ybh Qdhu.hot_layers).
Proof. intros At E f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
Lemma op_code f:List.In f op_names ->exists c,List.In c YFw/\fst c=f.
Proof.
intro I;unfold op_names in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)|exists(strlit "op_selfbalance",71)|exists(strlit "op_selfdestruct",255)];(split;[unfold YFw;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma set_op_code f:List.In f set_ops ->exists c,List.In c Q7c.YMA/\fst c=f.
Proof.
intro I;unfold set_ops in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)];(split;[unfold Q7c.YMA;cbn[List.In];tauto|reflexivity]).
Qed.
Theorem calls_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybs lean_rate YR s)open_rows).
Proof.
apply(YTs 3).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _ rounds_slab rounds_read)Q7c.YlK8) (Yab _ _ rounds_read_sets(Yab _ _(Yab _ _ QevK.rounds_destruct_sets QevK.rounds_no_code) (Yab _ _ QevJ.rounds_call_codes QevJ.rounds_read_codes)))) (Yab _ _(Yab _ _(Yab _ _ Given Qdzl.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds))Qdhu.hot_environment))).
intros input ctxt s0 k((((Rd&Rr) &Rs) & (Rt& (Rx&Rn) &Rc&Re)) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
assert(Slab:forall f,List.In f op_names ->forall z,reached YR s(Qca.bodyof f)z ->Qdjx.slab_reads(Qca.bodyof f)z)by(intros f I z Rz;destruct(op_code f I)as(c&Ic& <-);exact(Rd Late s At c Ic z Rz)).
assert(Sets:forall f,List.In f set_ops ->forall z,reached YR s(Qca.bodyof f)z ->Q7c.YkI(Qca.bodyof f)z)by(intros f I z Rz;destruct(set_op_code f I)as(c&Ic& <-);exact(Rs Late s At c Ic z Rz)).
rewrite open_rows_split;apply List.Forall_app;split.
- refine(read_set_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)_);intros f I z Rz.
change(List.In f(List.app reader_names(List.app set_ops[strlit "op_selfdestruct"])))in I;apply List.in_app_iff in I as[I|I];[|apply List.in_app_iff in I as[I|[<-|[]]]].
+apply List.in_map_iff in I as(c& <- &Ic);exact(conj(Rr Late s At c Ic z Rz)(conj(Rt Late s At c Ic z Rz)(Re Late s At c Ic z Rz))).
+refine(conj(Slab f _ z Rz)(conj(Sets f I z Rz)_));[|destruct(set_op_code f I)as(c&Ic& <-);exact(Rc Late s At c Ic z Rz)].
cbn[set_ops List.map List.In]in I;unfold op_names;cbn[List.map List.In];tauto.
+refine(conj(Slab _ _ z Rz)(conj(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z Rz)_));[unfold op_names;cbn[List.map List.In];tauto|].
intros e Ce;destruct(Rn s At z Rz e Ce).
- exact(rest_rows_alive _ _(slab_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Slab Sets)).
Qed.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>YLp QG.entry_call(set_clock k s0)lean_rate low_quick_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qdzl.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Qdhu.hot_environment calls_in_rounds))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Calls)s t j At M Heap Run W.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(proj2(low_opcodes YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (Calls s t At Run)s t j(reached_root _ _)M Heap Run W)).
Qed.
Lemma select_edge {F} (s:state 64 F):reached YR s(Seq Yex Ybo) (YaZ s).
Proof. refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). Qed.
End Premises.
Print low_quick_price.
Print low_cleanup_price.
Print low_done_exit.
End QevL.
Module QevM.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM Qca.
Import Qdju.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe.
Import Parameters.
Import HostMemory.
Import Qas QT QJ Qab Qnu QN QaT Qat QiA QlQ QM3 QVC QyD QnC Qhf QeC QdH.
Import QcK QAM QlM Qdjv QJe.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM QY.
Import Qwb QJ QY QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QIm Qsp.
Import Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import QhT Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP.
Import QiA QlQ QyD.
Import QdjX Qdjr Qdjs Qdjt QM3 QlM Qca.
Import Qdju Qdjv Qdjx.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy Qdk7 Qev5 QevF.
  Definition ready_ops:list mlstring:=Eval vm_compute in List.app set_ops[strlit "op_selfdestruct"].
Definition table_names:list mlstring:=Eval vm_compute in List.app reader_names ready_ops.
Definition read_set_plan:=Eval vm_compute in List.app((strlit "emit_transfer_log",[top;top;top])::(strlit "set_retdata",[top;(0,0)])::(strlit "warm_after_charge",[top;top])::call_plan) (List.map(fun f=>(f,[]:list rng))reader_names).
Definition read_set_table T X P:=fold_live lean_rate T X P 200 read_set_plan(code_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition read_set_rows:list YbJ:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_set_table T X P in List.map(fun f=>(f,([],plain_fee R f)))table_names).
Print read_set_rows.
Lemma read_set_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_set_table T X P in List.forallb(fun a:YbJ=>List.existsb(Ydc(fst a))table_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row R(fst a) (snd(snd a))))read_set_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Lemma code_row_sites {F}(root:prog 64)(start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) ->Q7c.YkI root start -> (forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->Ybs lean_rate root start code_row.
Proof.
intros Given Pre Hot St Here ps body sh D s vs At M H Lo Sh Rg.
assert(Eb:body=Yh guestFn_get_code).
{ assert(D0:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",panLang.One);(strlit "addr",panLang.One)],(Yh guestFn_get_code,pair_ret)))by(vm_compute;reflexivity).
cbn[fst code_row]in D;rewrite D0 in D;injection D as _<- _;reflexivity. }
refine(code_row_alive body s _ _ _ _ _ ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax)).
- intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)).
- intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q)).
- rewrite Eb in At|- *;intros u Au;exact(St _ s u(or_introl eq_refl)At Au).
- intros e Ae;exact(Here e(reached_trans _ _ _ _ _ _ At Ae)).
Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow low_base low_mid low_high few_paid set_rows Yl6 ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_set_table_hold:slab_reads root start ->Q7c.YkI root start -> (forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->List.Forall(Ybs lean_rate root start) (read_set_table T op_loops P).
Proof.
intros Rd St Hcode;unfold read_set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(code_row_sites root start Given Pre Hot St Hcode)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem read_set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(YaW root start)more_extras ->Yb2 lean_rate root start(Ydy few_pre) ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) -> (forall f,List.In f table_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z/\Q7c.YkI(bodyof f)z/\(forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e)) ->List.Forall(Ybs lean_rate root start)read_set_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)read_set_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(Yc8 f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s/\Q7c.YkI body s/\(forall e,reached body s(Yh guestFn_get_code)e ->code_here e))by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(YaW body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Yb2 lean_rate body s(Ydy few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:YcM QdYL.witness_rate body s(Qff.Ybh Qdhu.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YlS _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
exact(proj1(List.Forall_forall _ _)(read_set_table_hold body s G2 P2 H2(proj1 Rs)(proj1(proj2 Rs))(proj2(proj2 Rs)))(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
  Definition rest_rows:list YbJ:=Eval vm_compute in List.filter(fun a:YbJ=>negb(List.existsb(Ydc(fst a))ready_ops))slab_rows.
Lemma rest_checked:List.forallb(row_in slab_rows)rest_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma rest_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ybs lean_rate root start)slab_rows ->List.Forall(Ybs lean_rate root start)rest_rows.
Proof.
intro All;apply List.Forall_forall;intros a I;exact(proj1(List.Forall_forall _ _)All a(row_in_in _ _(proj1(List.forallb_forall _ _)rest_checked a I))).
Qed.
  Definition open_rows:list YbJ:=Eval vm_compute in List.app read_set_rows rest_rows.
Lemma open_rows_split:open_rows=List.app read_set_rows rest_rows.
Proof. vm_compute;reflexivity. Qed.
Print open_rows.
End QevM.
Module QevN.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm Qsp.
Import Qds Qfo Qcg QcO QBL QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qjq Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qdjk QT3 QUT QWv QWP Qdjm.
Import QiA QlQ QyD Qdjm.
Import QdjX Qdjr Qdjs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjt Qdjv Qdjy Qev5 QevE QevM.
  Definition fine_ranges:list rng:=Eval vm_compute in List.app[(96,159);(160,164);(165,239);(241,241);(242,242);(243,243);(244,244);(254,2^64-1)] (List.map(fun k=>(N.of_nat k,N.of_nat k)) (List.app(List.seq 0 84) (List.app(List.seq 86 10) (List.seq 246 8)))).
  Definition transient_mid T X P:=fold_live lean_rate T X P 200[(strlit "op_tstore",[]:list rng)] (low_mid T X P).
Definition low_mid_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(List.app open_rows(transient_mid T X P)))fine_ranges.
Definition low_mid_flat_of:=match low_mid_most with Some n=>n|None=>0 end.
Definition low_mid_flat:=Eval vm_compute in low_mid_flat_of.
Print low_mid_flat.
Lemma low_mid_checked:YdF low_mid_most low_mid_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition low_high_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(low_high T X P))split_all.
Definition low_high_flat_of:=match low_high_most with Some n=>n|None=>0 end.
Definition low_high_flat:=Eval vm_compute in low_high_flat_of.
Print low_high_flat.
Definition low_select R:=lwalk lean_rate(op_rows more_extras)op_loops[]R 200[]Yex.
Definition low_select_flat_of:=match low_select[(dispatch_name,([top],low_high_flat))]with Some n=>n|None=>0 end.
Definition low_select_flat:=Eval vm_compute in low_select_flat_of.
Print low_select_flat.
Definition low_exit_quote:=let T:=op_rows exit_given in let X:=op_loops in let P:=few_paid(op_rows more_extras)X in lwalk lean_rate T X P(low_exit T X P)200[]Ybo.
Definition low_exit_flat_of:=match low_exit_quote with Some n=>n|None=>0 end.
Definition low_exit_flat:=Eval vm_compute in low_exit_flat_of.
Print low_exit_flat.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk fold_live op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Lemma transient_mid_hold:List.Forall(Ybs lean_rate root start) (transient_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
unfold transient_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_mid_hold root start Given Pre Hot)].
Qed.
End Alive.
End QevN.
Module QevO.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qcz Qwb QJ QvJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM QaF Qab.
Import QbS QrF.
Import Qcm Qcz Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 QaQ QoL QQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qao Qay.
Import QJ Qbc QbS FrameIterationWork Qcm QlP.
Import QaP Qzk Qfl QwT Qa2 QjS Qjq Qdx Qcz Qcg Qff QlB.
Import QGP QeW Qff QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qao Qay QbM Qbc Qgz QlP QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QwT QjS Qfl QrF QBT QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import QaF FrameIterationWork Qcm Qab.
Import QlB QyD Qdjt QevN QdjX Qdjr Qdjs Qev5.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QevE QevM.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk op_rows op_loops Yel YfW fold_live grow.
  Definition low_quick_price:=Eval vm_compute in 139+low_mid_flat.
Definition low_cleanup_price:=Eval vm_compute in 31+low_exit_flat.
Definition low_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+low_exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
  Hypothesis Calls:List.Forall(Ybs lean_rate root start)open_rows.
Let skip:=[84;85;240;245].
Lemma low_ranges:List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)fine_ranges))Ykdg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a fine_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher low_mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ low_mid_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (proj2(List.Forall_app _ _ _) (conj Calls(transient_mid_hold root start Given Pre Hot)))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem low_opcodes s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->has_heap t/\room t<=room s/\ (k+lean_rate*room t<=low_quick_price+lean_rate*room s \/(exists b j,List.In(w2n b)skip/\~YbS s t k/\YvB s t b j/\k<=139+j) \/YbS s t k).
Proof.
intros At M Heap Run W.
destruct(YdS _ s t None YYS M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof low_ranges as All.
destruct(classic(YbS s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(Ym9 s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybp(YaZ s)pc)in*;set(entry:=Ya2 at_call(w2w b))in*.
destruct(YhL at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YMb YA 3 _ _ YW8(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YdS _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Y1v Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (Ykdh b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
pose proof(Yk6 root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yjn root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yc8 y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya2 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdp a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change low_quick_price with(139+low_mid_flat);lia.
Qed.
End Round.
End QevO.
Module QevP.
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
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import QJ QvJ Qff.
Import QjS Qjq QeC FrameIterationWork.
Import QAt Qhf Qoq Qcg QhT.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QhT QrL QIL.
Import QBd Qds Qfo Qcg QcO QF2 Qnv Qcl Qcn Qsa Qxq QDg QdjX QdjY QpU Qdjc.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr Qhv QeW QcJ QkV QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 QjS Qjq Qdx Qcg Qff Qoq.
Import Qnv QhT QrL QGP QeW Qff Qsa QKA QLy QdjX QdjY Qdjh.
Import Qdjc QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import Qdjl.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qcl Qcn Qfl Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qev4.
Import QBd Qnv QyD QevO QlQ Qdjv QXN QdjX Qdjr Qdjs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjy QevC Qdk7 QevD Qev5 QevE QevM.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(YdK _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(YdK _ _ "calculate_blob_gas_price" _ _ _(Ydr _ _ _ _(QdUm.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(YaW YR s)Yfd ->YbZ YR s(Yh guestFn_destroy_storage)YiL ->List.Forall(YaW YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers) ->YcM QdYL.witness_rate YR s(Qff.Ybh Qdhu.hot_layers).
Proof. intros At E f ps body rt n D Q;exact(YlS _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
Lemma op_code f:List.In f op_names ->exists c,List.In c YFw/\fst c=f.
Proof.
intro I;unfold op_names in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)|exists(strlit "op_selfbalance",71)|exists(strlit "op_selfdestruct",255)];(split;[unfold YFw;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma set_op_code f:List.In f set_ops ->exists c,List.In c Q7c.YMA/\fst c=f.
Proof.
intro I;unfold set_ops in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)];(split;[unfold Q7c.YMA;cbn[List.In];tauto|reflexivity]).
Qed.
Theorem calls_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybs lean_rate YR s)open_rows).
Proof.
apply(YTs 3).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _ rounds_slab rounds_read)Q7c.YlK8) (Yab _ _ rounds_read_sets(Yab _ _(Yab _ _ QevK.rounds_destruct_sets QevK.rounds_no_code) (Yab _ _ QevJ.rounds_call_codes QevJ.rounds_read_codes)))) (Yab _ _(Yab _ _(Yab _ _ Given Qdzl.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds))Qdhu.hot_environment))).
intros input ctxt s0 k((((Rd&Rr) &Rs) & (Rt& (Rx&Rn) &Rc&Re)) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
assert(Slab:forall f,List.In f op_names ->forall z,reached YR s(Qca.bodyof f)z ->Qdjx.slab_reads(Qca.bodyof f)z)by(intros f I z Rz;destruct(op_code f I)as(c&Ic& <-);exact(Rd Late s At c Ic z Rz)).
assert(Sets:forall f,List.In f set_ops ->forall z,reached YR s(Qca.bodyof f)z ->Q7c.YkI(Qca.bodyof f)z)by(intros f I z Rz;destruct(set_op_code f I)as(c&Ic& <-);exact(Rs Late s At c Ic z Rz)).
rewrite open_rows_split;apply List.Forall_app;split.
- refine(read_set_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)_);intros f I z Rz.
change(List.In f(List.app reader_names(List.app set_ops[strlit "op_selfdestruct"])))in I;apply List.in_app_iff in I as[I|I];[|apply List.in_app_iff in I as[I|[<-|[]]]].
+apply List.in_map_iff in I as(c& <- &Ic);exact(conj(Rr Late s At c Ic z Rz)(conj(Rt Late s At c Ic z Rz)(Re Late s At c Ic z Rz))).
+refine(conj(Slab f _ z Rz)(conj(Sets f I z Rz)_));[|destruct(set_op_code f I)as(c&Ic& <-);exact(Rc Late s At c Ic z Rz)].
cbn[set_ops List.map List.In]in I;unfold op_names;cbn[List.map List.In];tauto.
+refine(conj(Slab _ _ z Rz)(conj(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z Rz)_));[unfold op_names;cbn[List.map List.In];tauto|].
intros e Ce;destruct(Rn s At z Rz e Ce).
- exact(rest_rows_alive _ _(slab_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Slab Sets)).
Qed.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>YLp QG.entry_call(set_clock k s0)lean_rate low_quick_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qdzl.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Qdhu.hot_environment calls_in_rounds))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Calls)s t j At M Heap Run W.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(proj2(low_opcodes YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (Calls s t At Run)s t j(reached_root _ _)M Heap Run W)).
Qed.
Lemma select_edge {F} (s:state 64 F):reached YR s(Seq Yex Ybo) (YaZ s).
Proof. refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Yex Ybo)s(ValWord(n2w 0))eq_refl eq_refl)). Qed.
End Premises.
Print low_quick_price.
Print low_cleanup_price.
Print low_done_exit.
End QevP.
Module QevQ.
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
Import Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import Qwb QJ QvJ Qff.
Import QjS QlB QeC FrameIterationWork.
Import QAt Qhf Qkw Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN Qay Qa7 Qum QbM Qab.
Import QIm QtH Qsp QIN.
Import Qdjb Qds Qfo Qcg QEz QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QAa QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 QjS Qdx Qcg Qff QlB.
Import Qsp QGP QeW Qff QtH QKA QdjX Qdjg Qdjb.
Import Qdji QKB Qt1 Qhc QmY.
Import Base.
Import QN QT Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Import Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QjS Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB Qev4.
Import QyD Qdjt QevO.
Import Parameters SourceSemantics.
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qbjn Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QcQa QN.
Import SourceSemantics Parameters.
Import QcQc QaT QcQb QT Qcs Qap QJ QcQl QcQa QN Qby.
Import Parameters.
Import HostMemory.
Import Qdl QbF Qbe.
Import QaM Qdc QaX QaW QhI QbY QfS.
Import Qhl ProtectedGlobal.
Import QaT Qa9 Qat QbaY QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab QcX3 Q9o Q5F QcX2 QcR2 QcR6 QN Qa2 Qby QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa QcQa.
Import Qcp2 QbAp QRk Q3y QF4 Qe0.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp Qug.
Import QdKz Qfl Qsu QCY Qcp6 QeW QsG Q8e QaW SiteTracker.
Import QdL6 QdL0 QdL7 QN QT QaT Qab QiP QhA QaX QbX Qbe Qhl Qat Qa9 Qby Qwb.
Import ProtectedGlobal.
Import FrameIterationWork Qay QbM.
Import QtL QSF Qjc Qap Qny QJ QaQ QGt QiA.
Import QdKz Qny Qsp QdL6 QdL0 QdL7 QpU QiA QlQ Qds Qhc QmY Qkw QjS Qfl Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import QlB Qev4.
Import QevO QyD QeeO Qdjt.
Import QdjX Qdjr Qdjs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition log_mark(p:prog 64):option N:=match p with Seq(While _(Seq(panLang.Call _ f _)_))_=>if Ydc f(strlit "log_append")then Some Qede.counted_steps else None|_=>None end.
Definition YmtE p:bool:=match log_mark p with Some _=>true|None=>false end.
Lemma YlcK:QaW.Ye1 YmtE YR=[Seq YoK Yu2].
Proof. vm_compute;reflexivity. Qed.
Definition cut_merge_given:=List.app more_extras[List.last restore_given(strlit "state_restore",0);(strlit "htab_truncate",QeeR.thin_cut)].
Definition cut_union_row:YbJ:=(strlit "htab_union_into",([top;top],QeeE.YlvW)).
  Definition cut_undo_row:YbJ:=(strlit "state_restore",([top],QeeQ.quick_price)).
  Definition cut_merge_plan:=(strlit "stack_push",[top])::(strlit "set_retdata",[top;top])::(strlit "incorporate_child_on_success",[top])::(strlit "frame_epilogue",[])::YE2.
Definition cut_merge_exit T X P:=Ylvi lean_rate T X P log_mark 200 cut_merge_plan(QevG.copy_row::QevG.zero_row::cut_undo_row::cut_union_row::low_base T X P).
Definition YmtF:=let T:=op_rows cut_merge_given in let X:=op_loops in let P:=few_paid(op_rows more_extras)X in mwalk lean_rate T X P(cut_merge_exit T X P)log_mark 200[]Ybo.
Definition YmtG:=match YmtF with Some n=>n|None=>0 end.
Definition YmtH:=Eval vm_compute in YmtG.
Print YmtH.
Eval vm_compute in(Qede.counted_steps,QeeE.YlvW,List.map(fun a=>(fst a,snd(snd a))) (List.firstn 9(cut_merge_exit(op_rows cut_merge_given)op_loops(few_paid(op_rows more_extras)op_loops)))).
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk mwalk fold_live Ylvi op_rows op_loops Yel YfW grow.
Section Alive.
Context {F:Type} (start:state 64 F).
Let root:=YR.
Hypothesis Cst:panSem.code start=Yi.
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:YcM QdYL.witness_rate root start(Qff.Ybh Qdhu.hot_layers).
Hypothesis Logs:forall en,reached root start(Seq YoK Yu2)en ->has_heap en ->Ycl lean_rate en YoK Qede.counted_steps.
Hypothesis Union:Ybs lean_rate root start cut_union_row.
Hypothesis Restore:Ybs lean_rate root start cut_undo_row.
End Alive.
End QevQ.
Module QevR.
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
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl QaP QbM QY.
Import QJ QY.
Import QjS Qjq QeC FrameIterationWork.
Import Qhf Qoq Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qay Qa7 Qum QbM Qab.
Import QrL QIN.
Import Qdjb Qds Qfo Qcg QF2 Qcn QDg QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcg Qvu QJ QY.
Import alist.
Import Qhf.
Import QpU QiA QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QQ QdH QFO QAv QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr Qhv QeW QcJ QkV QY QN QaH Qay.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcn Qa2 QjS Qjq Qdx Qcg Qoq.
Import QrL QGP QeW QKA QdjX Qdjb.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QN QT QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ.
Import Qdjl.
Import QY Qay QbM QN QT QaP Qf0 QJ Qds Qhc QmY QjS Qcn Qfl QQ Qjq Qcg Qvu Qhf Qfo QeC.
Import FrameIterationWork Qab.
Import Qev4.
Import QyD QevI.
Import QevH QevQ QeeR.
Import QdjX Qdjs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk YbL low_opcodes.
  Definition YmtI:=Eval vm_compute in 31+YmtH.
Definition YmtJ:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+YmtH)).
Print YmtI.
Print YmtJ.
Lemma rate_pays:QdL2.YkhC<=lean_rate*16.
Proof. vm_compute;discriminate. Qed.
Lemma cut_merge_from {F} (s:state 64 F):List.Forall(YaW YR s)more_extras ->YaW YR s(List.last restore_given(strlit "state_restore",0)) ->YbZ YR s(Yh guestFn_htab_truncate)QeeR.thin_cut ->List.Forall(YaW YR s)cut_merge_given.
Proof.
intros Gm Un Ct;unfold cut_merge_given;apply List.Forall_app;split;[exact Gm|constructor;[exact Un|constructor;[|constructor]]].
refine(YdK _ _ "htab_truncate" _ _ _ Ct);vm_compute;reflexivity.
Qed.
  Lemma cut_inside:YmP YR(Yh guestFn_htab_truncate)QeeR.thin_cut.
Proof.
refine(Ya8 _ _ _ QeeR.thin_cut_covered);intros input ctxt s0 k H s At u r t j Re.
exact(H u r t j(reached_trans _ _ _ _ _ _ At Re)).
Qed.
Lemma union_code:FLOOKUP Yi(strlit "htab_union_into")=Some(match FLOOKUP Yi(strlit "htab_union_into")with Some(ps,_)=>ps|None=>[]end,(Yh guestFn_htab_union_into,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma union_row {F} (s:state 64 F):(forall x,reached YR s(Yh guestFn_htab_union_into)x ->mapped x ->has_heap x ->Ycl lean_rate x(Yh guestFn_htab_union_into)QeeE.YlvW) ->QlQ.Ybs lean_rate YR s cut_union_row.
Proof.
intros U ps body sh D x vs Re M H _ _ _;change(FLOOKUP Yi(strlit "htab_union_into")=Some(ps,(body,sh)))in D;rewrite union_code in D.
assert(E:body=Yh guestFn_htab_union_into)by congruence.
subst body;exact(U x Re M H).
Qed.
Lemma undo_row {F} (s:state 64 F):QeeQ.quick_reached YR s ->QlQ.Ybs lean_rate YR s cut_undo_row.
Proof.
intros Q ps body sh D x vs Re M H _ _ _.
assert(E:body=Yh guestFn_state_restore).
{ assert(K:match FLOOKUP Yi(strlit "state_restore")with Some(_,(b,_))=>b|None=>panLang.Skip end=Yh guestFn_state_restore)by(vm_compute;reflexivity).
change(FLOOKUP Yi(strlit "state_restore")=Some(ps,(body,sh)))in D;rewrite D in K;exact K. }
subst body;intros r t k E N W A.
exact(Q x r t k Re M E N W H A lean_rate ltac:(vm_compute;discriminate)).
Qed.
Section Premises.
Hypothesis Sm:YmP YR(Yh guestFn_destroy_storage)YiL.
Hypothesis Given:YkR Yfd.
End Premises.
End QevR.
Module QevS.
Import byte.
Import Qll QDe QpG QpI Qdx QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QT QJj Qap QQ QJ Qab QN QFj QH8 QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QJu QhE.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN QAM Qa6o Qa2i Qaci.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm QJ.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qsj QlT Qyj QFF QSB QvG.
Import Lia.
Import Ast HostMemory.
Import QN QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qby QaQ QdO QaT Qat Qas Qab ProtectedGlobal QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J QdOu QdOv QdOt QdOy Qjq QjS Qfl QbY QdPb QdSd QT QQ QN QbM QJ QeQ Qcg QdPO Qhj.
Import QdcF QdW5 QGP QdbW QdbX QdaH QaH QfF QN.
Import panSem.
Import QeuE SiteTracker QAM Qa3 FrameIterationWork QdN9.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Definition YmtK:=Eval vm_compute in Qeaa.few_pre.
Print YmtK.
Lemma YmtL {F} (s:state 64 F):List.Forall(YaW run_body s)Qjq.Yfd ->QdaH.frame_values s ->mapped s ->has_heap s ->YdR QFL.lean_rate s run_body YmtK.
Proof.
intros G V M H.
refine(Qeaa.few_precompile_paid run_body s G _ s(reached_root _ _)M H).
split;[split|].
- intros g e At Me;destruct g.
+exact(Qdd5.G1.route_msm s(proj1 M)V e At).
+exact(Qdd5.G2.route_msm s(proj1 M)V e At).
- intros e At Me;exact(QdaI.route_pairs s(proj1 M)V e At).
- intros e At Me;exact(QdbW.route_pairs s(proj1 M)V e At).
Qed.
End QevS.
Module QevT.
Import byte.
Import Qaj Qll QDe QpG QpI Qdx Qav QaW QkF Qat QAL Qwz QiK Qby Qra.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QDs Qas Qil Qy3 QlZ QIC QID QIz QIK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFf Qdl QZ QT QJj Qap QQ QJ Qab QY QN QG Qoj QFj QH8 Qca QcK Qxd QjJ Qkm.
Import SiteTracker QoQ QbF.
Import QuF QJC QJu Qf1 QhE.
Import ListNotations.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav Qaj QJ QN Qak QAM Qa6o Qa2i Qaci Qbs QbN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT.
Import SiteTracker Qkm QJ Qaj.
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
Import Qat Qa9 QZ QaQ QaM QY QJ Qab QQ Qak QvP Qh5.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qsj QlT Qyj QFF QaW QSB QvG QY.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QZ QaM QcJ Qak QJ Qab Qsj Q8z QJ3 QDo QvG QtW QeW.
Import ffi.
Import Base.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import alignment.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qby QaQ QdO QG QaT Qat Qas QZ Qab ProtectedGlobal Qaj QaM QFu QET Qh5 SiteTracker QbX Qda Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J QaA Qavb Qavn Qa9 QhA Qdc QbN Qbs QhI QfS QWx QiZ QcGX Qs9 QaP.
Import Qav QaX QWA QPM Qb1J QaW QdOu QdOv QdOt QdOy QdOx QjS Qfl Qak QbY QdPb QdSd QT QQ QN QbM QJ QY QeQ Qcg Qff QdPO Qhj.
Import QdcF QdW5 QGP QdbW QdbX QdaH Qck QaH QfF QN QeoT.
Import panSem.
Import QeoU Qeu2 QeuE QjX SiteTracker QuF QAM Qa3 FrameIterationWork QdN9.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Local Abbreviation run_body:=(Yh guestFn_run_precompile).
Local Abbreviation YfO:=(Yh guestFn_frame_start).
Definition YmtM:mlstring*N:=(strlit "run_precompile",QevS.YmtK).
Definition YmtN:=[strlit "frame_prologue";strlit "frame_start"].
Definition YmtO base seed:=match way_rows(Yjj base) (YmtM::seed)YmtN with|Some l=>Ymjq(Yjj base)l start_call|None=>None end.
Definition skip_row:mlstring*N:=(strlit "run_precompile",0).
Definition lean_quote base seed:=match way_rows(Yjj(skip_row::base))seed[strlit "frame_prologue";strlit "frame_start"]with|Some l=>Ymjq(Yjj(skip_row::base))l start_call|None=>None end.
Definition tail_quote base n:=Ymjq(Yjj base) [(strlit "run_frames",n)]Yqq.
Definition most(a b:option N):=match a,b with Some x,Some y=>Some(N.max x y)|_,_=>None end.
Lemma most_some a b n:most a b=Some n ->exists x y,a=Some x/\b=Some y/\n=N.max x y.
Proof. destruct a,b;try discriminate;intros[= <-];eauto. Qed.
Definition split_quote base seed terminal:=plus(Some 1) (most(plus(YmtO base seed) (tail_quote base(Ymrf terminal))) (plus(lean_quote base seed) (Ymjq(Yjj base)seed Yqq))).
  Definition driver_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "go") &&hasc(strlit "frame_epilogue")p|_=>false end.
Definition driver_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_frames"].
Definition no_driver f:=negb(in_list driver_users f).
Example driver_closed:forallb(YaD driver_mark no_driver)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example driver_inside:match driver with Dec _ _ _ p=>excludes_site driver_mark no_driver p|_=>false end=true/\driver_mark driver=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma driver_once {F}(s e:state 64 F):code s=Yi ->reached driver s driver e ->e=s.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof(proj1 driver_inside)as In;pose proof(proj2 driver_inside)as Mk;pose proof(YfE _ _ _ _ C Edge)as Cu.
destruct driver eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaR driver_mark no_driver driver_closed _ _ _ _ Cu In Tail)as Bad;rewrite Mk in Bad;discriminate Bad.
Qed.
Lemma tail_entry {F}(u e:state 64 F):code u=Yi ->reached Yqq u driver e ->Yx e=Yx u.
Proof.
intros C R;destruct(Yh9 driver_mark(named[strlit "run_frames"])no_driver driver_closed Yqq u _ e C ltac:(vm_compute;reflexivity)R(proj2 driver_inside))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymrn in N;subst f.
assert(x=u)as ->.
{ change(lreach(Seq drive(panLang.Return(loc "child")))u c x)in L.
destruct(YdW _ _ _ _ _ L)as[(-> &_)|[Way|(z&_&Bad)]];[contradiction Here| |exfalso;exact(Yfj _ _ _ _ _ _ Bad Here eq_refl)].
refine(proj2(plain_call _ _ _ _ _ _ _ Way));exact Logic.I. }
assert(b=driver)as ->by(rewrite(Qca.entry_body u _ _ _ _ _ C En);reflexivity).
pose proof(driver_once(set_locals ls(dec_clock u))e C In)as ->;reflexivity.
Qed.
Lemma done_frame {F}(s t:state 64 F):Yx t=Yx s ->Yl3 s ->Yl3 t.
Proof. intros Eq(rec&G&K);pose proof(f_equal fst Eq)as M;pose proof(f_equal snd Eq)as Gl;change(memory t=memory s)in M;change(globals t=globals s)in Gl;exists rec;unfold Yl in*;rewrite M,Gl;auto. Qed.
Theorem call_stops {F}(s u e:state 64 F):code s=Yi ->reached start_call s run_body e ->evaluate(start_call,s)=(None,u) ->Yl3 u.
Proof.
intros C R E.
destruct(to_run[strlit "frame_start"]start_call s e C ltac:(vm_compute;reflexivity)R)as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
apply Ymrn in N;subst f.
assert(Q:c=start_call/\x=s)by(refine(plain_call _ _ _ _ _ _ _ L);exact Logic.I);destruct Q as(-> & ->).
assert(b=YfO)as ->by(rewrite(Qca.entry_body s _ _ _ _ _ C En);reflexivity).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&p&l1&sh&ret&z&Args&Look&Body&_& ->).
injection Args as<-.
destruct Here as(_&Ar);cbn in Ar;subst args;destruct En as(v2&A2&K2&_);injection A2 as<-.
rewrite K2 in Look;injection Look as<- <- <-.
pose proof(Ymrr _ _ _ _(C:code(set_locals ls(dec_clock s))=Yi)In Body)as Stop.
exact(done_frame z _ eq_refl(Ymrs z Stop)).
Qed.
Section Row.
Context {F:Type}(C:N).
Local Opaque exit_price YJX Ybh Yjj.
Lemma launch_pairs(s:state 64 F):panSem.code s=Yi -> (forall en,reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->Qdcr.pairs_ok(Yh guestFn_frame_start)en) ->forall u,reached start_call s run_body u ->QdaH.frame_values u.
Proof.
intros C0 All u R.
destruct(reached_first_step _ _ _ _ R)as[(Bad&_)|(p1&s1&Edge&Rest)];[discriminate Bad|].
assert(Path:reached Ycj s p1 s1)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge]).
unfold start_call in Edge;inversion Edge;subst.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&_&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C0 Fn Look)as ->.
exact(All _ Path eq_refl u Rest).
Qed.
Theorem split_launch base seed terminal b start0 root(x s:state 64 F):reached QG.entry_call start0 root x ->Ymrd start0 -> (forall e,reached root x run_body e ->QdaH.frame_values e ->mapped e ->has_heap e ->YdR C e run_body QevS.YmtK) ->Ybt C root x YR terminal ->reached root x Ycj s ->mapped s ->has_heap s ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) -> (forall en,reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->Qdcr.pairs_ok(Yh guestFn_frame_start)en) ->split_quote base seed terminal=Some b ->YdR C s Ycj b.
Proof.
intros Top Once Fund Dear Rs Ms Hs G R Pairs Qb.
pose proof(YBK root x base G)as E.
unfold split_quote in Qb;apply plus_some in Qb as(one&rest& [= <-] &Qb& ->).
apply most_some in Qb as(p1&p2&Q1&Q2& ->).
apply plus_some in Q1 as(f&d&Qf&Qd& ->);apply plus_some in Q2 as(l&w&Ql&Qw& ->).
change Ycj with(Seq start_call Yqq)in Rs|-*.
assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(More:forall n m,n<=m ->YdR C s(Seq start_call Yqq)n ->YdR C s(Seq start_call Yqq)m).
{ intros n m Le P r t k Ev Nt W;destruct(P r t k Ev Nt W)as(A&B);split;[lia|exact B]. }
destruct(classic(exists e,reached start_call s run_body e))as[(e&Yes)|No].
- apply(More(1+(f+d)));[lia|];refine(Ymk3 C s start_call Yqq f d Ms Hs _ _).
+pose proof(YBK _ _ _(Ymk2 _ _ _ _ _ As G))as Es.
unfold YmtO in Qf;destruct(way_rows _ _ YmtN)as[l1|]eqn:Q3;[|discriminate Qf].
assert(Seed:YcM C start_call s(Ybh(YmtM::seed))).
{ refine(Ywp C start_call s seed(strlit "run_precompile")QevS.YmtK(Ymk1 C _ _ _ _ _ As R)_).
intros ps p sh D.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(run_body,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae;exact(Fund en(reached_trans _ _ _ _ _ _ As Ae) (launch_pairs s Cs Pairs en Ae)). }
pose proof(Ymjz C start_call s _ YmtN Es(YmtM::seed)l1 Seed Q3)as Rl.
exact(Ymk0 C start_call s _ l1 start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
pose proof(call_stops s u e Cs Yes Ev)as Done.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
assert(Gu:List.Forall(YaW Yqq u)base)by exact(Ymk2 _ _ _ _ _ Au G).
refine(Ymk0 C Yqq u _[(strlit "run_frames",Ymrf terminal)]Yqq d(YBK _ _ _ Gu)_ Qd u(reached_root _ _)Mu Hu).
refine(Ywp C Yqq u[] (strlit "run_frames") (Ymrf terminal) (YktH _ _ _)_).
intros ps p rt D;assert(Fn:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros en Ae Me He.
exact(Ymrg C terminal start0 root x Once Top Dear en(reached_trans _ _ _ _ _ _ Au Ae)Me He(done_frame u en(tail_entry u en(proj1 Mu)Ae)Done)).
- apply(More(1+(l+w)));[lia|];refine(Ymk3 C s start_call Yqq l w Ms Hs _ _).
+assert(Gs:List.Forall(YaW start_call s) (skip_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst skip_row]in D.
assert(Fn:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "run_precompile"))=Some run_body)by(vm_compute;reflexivity).
rewrite D in Fn;cbn in Fn;injection Fn as ->.
intros u r t k Hu;exfalso;exact(No(ex_intro _ u Hu)). }
pose proof(YBK _ _ _ Gs)as Es.
unfold lean_quote in Ql;destruct(way_rows _ seed _)as[l1|]eqn:Q3;[|discriminate Ql].
pose proof(Ymjz C start_call s _ _ Es seed l1(Ymk1 C _ _ _ _ _ As R)Q3)as Rl.
exact(Ymk0 C start_call s _ l1 start_call l Es Rl Ql s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(Ymk0 C root x _ seed Yqq w E R Qw u Au Mu Hu).
Qed.
Theorem split_row base seed terminal a b n root start0(x:state 64 F):reached QG.entry_call start0 root x ->Ymrd start0 -> (forall e,reached root x run_body e ->QdaH.frame_values e ->mapped e ->has_heap e ->YdR C e run_body QevS.YmtK) ->Ybt C root x YR terminal ->panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(Ye1 p QG.entry_call) \/p q=false) ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) -> (forall p,reached root x preparation p ->YbZ preparation p(Yh guestFn_state_restore)QFh.YIf) -> (forall s en,reached root x Ycj s ->reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->Qdcr.pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->split_quote base seed terminal=Some b ->Ymjy a b base seed=Some n ->Ybt C root x Ycq n.
Proof.
intros Top Once Fund Dear C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YBK root x base G)as E.
refine(Qdqf.deep_quote_ok Ymjo _ _ _(Ybh seed)400%nat C root x(YUx root x[] (Yjj base)E(List.Forall_nil _))E R _ Ycq n Q).
intros p Mk s Rs Ms Hs;destruct Ymjp as(S1&S2&N1&Y1);unfold Ymjo in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(YaW preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(Ymk0 C preparation s _(Ymjs seed)preparation a(YBK _ _ _ Gs) (fun f ps p sh n D Q=>Ymk1 C _ _ _ _ _ Rs R f ps p sh n D(Ymjv seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
exact(split_launch base seed terminal b start0 root x s Top Once Fund Dear Rs Ms Hs G R(fun en=>Pairs s en Rs)Qb).
Qed.
End Row.
End QevT.
Module QevU.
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
Import extra.
Import alist.
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 QY Qby Qup Qmv Qwr QJs Qab QT QQ QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQc QN QG QaT.
Import words alignment.
Import QcQb QT Qcs Qap QQ QJ QY QN QG Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QQ QY QgW QaX QG Qak QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT Qaf.
Import panSem.
Import Qas QT QQ QJ Qab QN QaT Qnu Qap QG Qa9 Qat QbaY QY.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QQ QJ Qab Q9o QN QG Qa2 Qby QY QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import Qcl Qcn QcR Qfl QN QT QJ QQ Qaf QY QbX QeW QsG Qak SiteTracker FrameIterationWork.
Import QbF.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf QG2 QHj QG QaH.
Import Qak Qa3 Qf0 FrameIterationWork QbY.
Import panProps.
Import words.
Import Qefk Qeu2 QbY Qak Qcg.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
  Theorem YmtP rate terminal:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YdR rate s YR terminal) ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Ymrd start/\ forall row fin sys,reached QG.entry_call start YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row Yae sys ->Ybt rate Yae sys YR terminal).
Proof.
intro Dear;refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ Ymre Dear))).
intros input ctxt s0 k(Facts&Once&Row);unfold Yef in Facts;cbv zeta in Facts|-*;destruct Facts as(M&_).
split;[exact Once|].
intros row fin sys Root Run Site a R Ma Ha.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Top.
destruct(Yly4 row fin a(YN _ _(proj1 M)_ _ Root)Run(reached_trans _ _ _ _ _ _ Site R))as(y&Y).
exact(Row a y(reached_trans _ _ _ _ _ _ Top R)Y Ma Ha).
Qed.
End QevU.
Module QevV.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qrl QcJq QdJY.
  Import QdOs.
  Definition put_hashes_price:N:=3000000000000.
Theorem put_hashes_work F:@Yb1 F YA(Yh guestFn_tx_put_blob_hashes)put_hashes_price.
Proof.
refine(Yhy1 YkpO 30 _[strlit "dst";strlit "buf";strlit "n"]_(YkpP F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold put_hashes_price in Hx;change(3000000000000)with 3000000000000 in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_blob_hashes,YkpO;walk;try solve[apply Hx;nums].
1:match goal with|- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>apply(Ye2(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "dst",ValWord d);(strlit "buf",ValWord b);(strlit "n",ValWord n)] /\chain b 32 i/\a<=2000+3000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|unfold after;lia]]. }
1:{ intros l u a(i&p&q& -> &Ch&Co);pose proof(YkpH b 32 i eq_refl Ch)as Top;unfold YgD in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with S:_/\YkpI _ _|- _=>destruct S as[_ S];unfold YkpI in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
refine(YkpQ b 32 i _ eq_refl eq_refl Ch eq_refl _);match goal with S:inside _ _|- _=>refine(YkpR _ _ S _)end;vm_compute;discriminate. }
all:stuck Hx.
Qed.
End QevV.
Module QevW.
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
Import QT QQ QaQ QJ QG QaT QbH Qlc QbY QaF1 QiF Qbn Qao Qab.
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
Import QG Qem QeN Qso Qwq QsZ QPV Qbe Qap Qa7 Qum Qab QbM QaP Qf0 Qbn Qao QT QQ.
Import FrameIterationWork QJ Qbq.
Import Qds QeC Qhc Qfo QmY QjS Qcl Qcn Qfl Qa8 QdKK QdJK QdJj QdJY QdOs QdOw Qcg QdpO QdOx.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdpP QG QdqX QdPb QdPO Qdqb QdqZ Qbn Qao Qa8 Qj2.
Definition row_fee:=Eval vm_compute in match Yda(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Yb1 F YA blob_row row_fee.
Proof. apply(YdY(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(Ylcz,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Import QdpP.
Definition YmtQ {F} root(start:state 64 F):=YaW root start(strlit "ws_get_account_optional",QdZI.optional_cost).
Lemma YmtR:covered_starts(fun _ _ s0 k=>YmtQ QG.entry_call(set_clock k s0)).
Proof.
refine(Ya8 _ _ _ QdZI.account_prices_ok).
intros input ctxt s0 k Env ps p sh D.
refine(Env(strlit "ws_get_account_optional")ps p sh QdZI.optional_cost D _).
vm_compute;reflexivity.
Qed.
Definition YmtS:= (strlit "tx_put_blob_hashes",QevV.put_hashes_price):: (strlit "calculate_blob_gas_price",1700000100)::(strlit "ws_get_account_optional",QdZI.optional_cost):: (strlit "get_code",Qdm4.code_price)::(strlit "htab_get",Qdm4.get_price):: (strlit "htab_set",QdVR.YJ9)::Ylcw.
Definition YmtT:=List.map strlit["record_pre_state_read";"get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"is_account_alive";"account_deployable";"ext_code_of";"jset";"jdel";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"set_account_balance";"create_ether";"move_ether";"set_code";"create_finish";"is_warm_address";"warm_address";"prepare_dispatch"] ++signing_plan.
Definition refresh:=Eval vm_compute in List.fold_left signing_step YmtT YmtS.
Lemma YmtU:List.fold_left signing_step YmtT YmtS=refresh.
Proof. vm_cast_no_check(eq_refl refresh). Qed.
Lemma YmtV {F} root(start:state 64 F):YmtQ root start ->List.Forall(YaW root start)Ylcw ->List.Forall(YaW root start)refresh.
Proof.
intros Ac Old.
assert(S:List.Forall(YaW root start)YmtS).
{ constructor;[refine(QdPb.put_given _ _ _ _ _ _(Ydr _ _ _ _(QevV.put_hashes_work F)));vm_compute;reflexivity|].
constructor;[refine(QdPb.put_given _ _ _ _ _ _(Ydr _ _ _ _(Qeh9.quick_blob_price F)));vm_compute;reflexivity|].
constructor;[exact Ac|].
constructor;[refine(QdPb.put_given _ _ _ _ _ _(Ydr _ _ _ _(Qdm4.code_budget F)));vm_compute;reflexivity|].
constructor;[refine(QdPb.put_given _ _ _ _ _ _(Ydr _ _ _ _(Qdm4.YlVp F)));vm_compute;reflexivity|].
constructor;[refine(QdPb.put_given _ _ _ _ _ _(Ydr _ _ _ _(QdVR.YWs F)));vm_compute;reflexivity|exact Old]. }
rewrite<-YmtU.
exact(Yp4 signing_step(List.Forall(YaW root start)) (signing_step_ok root start)YmtT YmtS S).
Qed.
Definition check_quote:=YJX check_marks(Yjj refresh)(Yh guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::refresh.
Theorem check_ok {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(YaW q x)refresh ->List.Forall(YaW q x)check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YUx _ _ _ _(YBK _ _ refresh G)_ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(YktA _ _ _ _ R _ _ _).
destruct Yld5 as(_&_&_&Only&_).
exact(YktF start _ _ _(proj1 M)Only(Yld7 start M _(Ydr _ _ _ _ row_work))p H).
Qed.
Print check_price.
End QevW.
Module QevX.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbn Qao QN QT Qds QeC QFy QyR.
Open Scope N_scope.
Import QdbK Qddj Qdjq QdJi.
Local Opaque evaluate Yi.
Definition dawn_step:=(1%nat,(strlit "bn254_pairing_check",[top;top])).
Definition dawn_rows:=Eval vm_compute in more_rows YRA(zero_row::YlLd)dawn_step.
Definition dawn_body:=Yh guestFn_pre_alt_bn128_pairing_check.
Definition dawn_value t:=match record_body YRA t 400 dawn_body[]with Some o=>rc o|None=>0 end.
Definition dawn_price:=Eval vm_compute in dawn_value dawn_rows.
Print dawn_price.
Eval vm_compute in dawn_value YlJ4.
Eval vm_compute in dawn_value(zero_row::YlJ4).
Lemma dawn_checked:list_eqb YkVd(more_rows YRA(zero_row::YlLd)dawn_step)dawn_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma dawn_sound {F}:List.Forall(row_fine F)dawn_rows.
Proof.
rewrite<- (YkVf _ row_same _ _ dawn_checked).
exact(YkVi YRA _ dawn_step YlJ3(List.Forall_cons _(zero_row_fine F) (List.Forall_cons _(YlLi F)YlJ6))).
Qed.
Theorem dawn_fine {F}:@Yb1 F YA dawn_body dawn_price.
Proof. refine(YkWo YRA dawn_rows dawn_body dawn_price YlJ3 dawn_sound _). vm_cast_no_check(eq_refl true). Qed.
End QevX.
Module QevY.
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
Import Qat Qa9 QaQ QaM Qcv QJ Qab QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg Qff QdPO Qfl QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5.
Import QdWp Qvu QdWx Qeui.
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=match p with|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a) (if has_loop pivot a then plain b else surcharge b)) |Dec _ _ _ b=>plus(Some(YA p))(surcharge b) |DecCall key sh f args b=>match Ymsp key sh f args b with|Some d=>plus(Some(YA p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b))) |None=>plus(Some(YA p))(plus(match YkUu prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YA p+flat)else None|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:Ymsn root start.
Hypothesis plain_ok:forall p n,plain p=Some n ->Ybt C root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Hypothesis body_ok:Ybt C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ybt C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply plus_some in Q as(x&y& [= <-] &Q& ->).
eapply Y1S;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
destruct(has_loop pivot p1).
+eapply Y1S;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+eapply Y1S;[exact(paid_seq C _ _ _ _ _ _(plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as<-;apply bool_decide_spec in D;subst.
eapply Y1S;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+intros ps body rt H;rewrite incorporated_lookup in H;injection H as<- <- <-;exact body_ok.
+vm_compute;reflexivity.
+intros;discriminate.
- lazymatch type of Q with context[Ymsp ?key ?sh ?f ?args ?tail]=>destruct(Ymsp key sh f args tail)as[d|]eqn:Size end.
{ apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as<-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply Y1S;[refine(Ymsq C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
rewrite<-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUt C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qvu.YkUx C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End QevY.
Module QevZ.
Import Qao.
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
Import Qat Qa9 QaQ QaM Qcv QY QJ Qab QQ Qak QvP Qh5 Qaf.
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
Import Qhv Qsj QA2 QlT Qyj QC6 Qnx QGg QFF QaW QfA Qyp QqO QPI QuY QSB QvG QY QkV.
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
Import QG QN QQ QaM QqO QcJ Qak QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG Qc4 QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN QJ Qaf QY QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM Qnx Qar Qak QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qc4 Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qcv Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 Qay Qao QaP.
Import QaX QaW QWA QPM Qb1J Qhv QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QaW QY QdOu QdOv QdOt QdOy QdpI Qcg Qff QdOx QdPO Qjq QjS Qfl QdLF QdPP Qak QbY QFv QdPb QdSd QdW4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdW5 QdWn.
Import QdWp Qvu QdWx Qcz QCZ QhT.
Import QdWz Qdz9 Qdtr QKA QdVh Qenb.
  Definition YmtW:N:=Qev1.capped_flat.
Import QdcF QeoK Qev3 QbY.
  Definition YmtX:=Eval vm_compute in QelS.Ymbd.
  Import Qdpt QdqD QdU0 QdqU QeoQ QdqZ QevW.
  Definition way_price loops c l p:=exit_price(YJX loops c)c(Ybh l)p.
Fixpoint way_table loops(c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c((f,n)::l)fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price YJX Ybh.
Theorem way_table_ok loops c names:Yhi root start c ->Ykre root start loops ->forall l m,YcM C root start(Ybh l) ->way_table loops c l names=Some m ->YcM C root start(Ybh m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn[way_table]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(Ywp C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlJW _ c(Ybh l)C root start(YUx root start loops c E L)E R p n W).
Qed.
End Table.
Definition sign_tx:list(mlstring*N):=(strlit "pre_alt_bn128_pairing_check",QevX.dawn_price)::((strlit "state_restore",QdXh.capped_restore_price)::(strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",Y5O)::check_list).
Lemma port_decl:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "pre_modexp"))=Some(Yh guestFn_pre_modexp).
Proof. rewrite QdjX.decl_modexp;reflexivity. Qed.
Lemma restore_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "state_restore"))=Some(Yh guestFn_state_restore).
Proof. vm_compute;reflexivity. Qed.
Lemma band_modexp {F} root(start:state 64 F):Ybt band_tx_rate root start(Yh guestFn_pre_modexp)QeoR.modexp_paid.
Proof.
intros s R M H;refine(YGH QeoR.lean_rate band_tx_rate s _ _ _ _ M H(QeoR.direct_exp root start s R M H));vm_compute;[discriminate|reflexivity].
Qed.
Definition pre_seed:list(mlstring*N):=(strlit "state_restore",Qeu5.reef_fee)::((strlit "pre_modexp",QeoR.modexp_paid)::(strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",YmtW)]).
Import QcZ Qdqf.
Definition tail_tx:=(strlit "state_restore",QFh.YIf)::sign_tx.
Definition tail_fee:=Eval vm_compute in match way_price[] (Yjj tail_tx) []Yjy with Some v=>v|None=>0 end.
Lemma tail_checked:way_price[] (Yjj tail_tx) []Yjy=Some tail_fee.
Proof. vm_cast_no_check(eq_refl(Some tail_fee)). Qed.
Import QeoU QdbW Qck QfF.
Definition early_rows:=Eval vm_compute in match way_table[] (Yjj sign_tx)pre_seed[strlit "depth0_prepare"]with Some l=>l|None=>[]end.
Lemma early_checked:way_table[] (Yjj sign_tx)pre_seed[strlit "depth0_prepare"]=Some early_rows.
Proof. vm_cast_no_check(eq_refl(Some early_rows)). Qed.
Definition prep_fee:=Eval vm_compute in match prep_quote sign_tx early_rows with Some n=>n|None=>0 end.
Lemma prep_checked:prep_quote sign_tx early_rows=Some prep_fee.
Proof. vm_cast_no_check(eq_refl(Some prep_fee)). Qed.
Definition launch_fee:=Eval vm_compute in match QevT.split_quote sign_tx early_rows YmtX with Some n=>n|None=>0 end.
Lemma launch_checked:QevT.split_quote sign_tx early_rows YmtX=Some launch_fee.
Proof. vm_cast_no_check(eq_refl(Some launch_fee)). Qed.
Definition message_fee:=Eval vm_compute in match Ymjy prep_fee launch_fee sign_tx early_rows with Some n=>n|None=>0 end.
Lemma message_checked:Ymjy prep_fee launch_fee sign_tx early_rows=Some message_fee.
Proof. vm_cast_no_check(eq_refl(Some message_fee)). Qed.
Definition depth_rows:list(mlstring*N):=(strlit "process_message",message_fee)::early_rows.
Print prep_fee. Print launch_fee. Print message_fee.
Lemma tail_position:QeoV.stop_at 6%nat creation_body=Yjy.
Proof. reflexivity. Qed.
Definition creation_quote:=QeoV.Yb4d 10%nat tail_fee(YJX[] (Yjj sign_tx)) (Yjj sign_tx) (Ybh depth_rows)6%nat.
Definition creation_fee:=Eval vm_compute in match creation_quote creation_body with Some v=>v|None=>0 end.
Lemma creation_checked:creation_quote creation_body=Some creation_fee.
Proof. vm_cast_no_check(eq_refl(Some creation_fee)). Qed.
Definition create_rows:=(strlit "process_create_message",creation_fee)::depth_rows.
Definition pre_rows:=Eval vm_compute in match way_table[] (Yjj sign_tx)create_rows[strlit "process_message_call"]with Some l=>l|None=>[]end.
Lemma pre_rows_are:way_table[] (Yjj sign_tx)create_rows[strlit "process_message_call"]=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Print tail_fee.
Print creation_fee.
Import Qeun Qdqf.
Definition live_mark(p:prog 64):=if warm_mark p then true else if Ykpn p then true else Ykq6 p.
Definition live_fee(p:prog 64):=if warm_mark p then QdqD.warm_price else if Ykpn p then QdqD.slots_price else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee(YJX tx_loops(Yjj sign_tx)) (Yjj sign_tx) (Ybh pre_rows)400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price[] (Yjj sign_tx) []short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:YZ6(row_price[] (Yjj sign_tx) []short_exit)exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(YA YbgB+(merge_base+0)+exit_fee).
Import QesZ.
Definition small_entry:=Eval vm_compute in 1+(YA Ybb+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import QevY.
Definition small_quote:=QevY.surcharge band_tx_rate small_entry pre_plain(Yjj sign_tx) (Ybh pre_rows).
Import Qese Qar.
Definition first_op:=Qc4.fresh_tx_call.
Definition later_op:=Ydv false.
Definition first_quote:=row_price[] (Yjj sign_tx) []first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:YZ6 first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:YZ6(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition credit_rate:=Eval vm_compute in 511000000000-both_bytes.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Print small_flat.
Print first_cost. Print later_cost. Print credit_rate. Print both_bytes.
Eval vm_compute in((first_cost+later_cost+21999)/22000).
Eval vm_compute in(N.leb band_tx_rate credit_rate).
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque QevY.surcharge Yjj Ysn message_rows row_table way_table exit_price row_price row_quote YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy del_paid_price deep_quote.
Theorem both_local:YmtQ QG.entry_call start ->(forall e,reached QG.entry_call start(Yh guestFn_run_precompile)e ->List.Forall(YaW(Yh guestFn_run_precompile)e)Qjq.Yfd) ->Qeui.Ymsn QG.entry_call start ->(forall x,reached QG.entry_call start Yae x ->YZ x) ->List.Forall(YaW QG.entry_call start)Ysn ->row_counts start ->Ykre QG.entry_call start tx_loops ->YbZ QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->YbZ QG.entry_call start(Yh guestFn_state_restore)QdXh.capped_restore_price ->Ybt band_tx_rate QG.entry_call start(Yh guestFn_state_restore)Qeu5.reef_fee -> (forall u,reached QG.entry_call start Yjy u ->YbZ Yjy u(Yh guestFn_state_restore)QFh.YIf) -> (forall sys s,reached QG.entry_call start Yae sys ->reached Yae sys merge_program s ->QbT.Ybq s merge_program Y5O) ->Ybt band_tx_rate QG.entry_call start YMZ del_paid_price ->forall x,reached QG.entry_call start Yae x ->Ybt band_tx_rate Yae x(Yh guestFn_set_delegation)YmtW ->mapped x ->has_heap x ->cheap_destroys Yae x ->(Ybt band_tx_rate Yae x(Yh guestFn_run_frames)joint_frames_total/\ Qeu2.Ymrd start/\Ybt band_tx_rate Yae x FrameIterationWork.YR YmtX) -> (forall p,reached Yae x QaH.preparation p ->YbZ QaH.preparation p(Yh guestFn_state_restore)QFh.YIf) -> (forall s en,reached Yae x Ycj s ->reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->Qdcr.pairs_ok(Yh guestFn_frame_start)en) ->forall d,Ybt band_tx_rate Yae x YcTh(low_builder+low_both*d) ->YbZ Yae x merge_program(merge_base+merge_byte*d) ->YdR credit_rate x Yae(small_flat+both_bytes*d).
Proof.
intros Ac PreGiven Hot Arenas G Counts Loops Receipt Undo Restore Quick Merge Sweep x Rx Rows Mx Hx Destroy(Frames&Once&Closing)PrepUndo Pairs d Builder Cheap.
assert(Gl:List.Forall(YaW Yae x)sign_tx).
{ apply List.Forall_cons;[refine(QdPb.put_given _ _ _ _ _ _(Ydr _ _ _ _ QevX.dawn_fine));vm_compute;reflexivity|].
apply List.Forall_cons;[refine(QdPb.put_given _ _ _ _ _ _(YktA _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ Ykt6(YktA _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ Ykt7 _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply YmtV;[exact(YktB _ _ _ _ Rx _ Ac)|];apply(Ylcx _ _ _ M Rx);apply Ylcc;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ Rx a). }
pose proof(YBK Yae x sign_tx Gl)as E.
assert(Seed:YcM band_tx_rate Yae x(Ybh pre_seed))by exact(YktG _ _ _ _ _ _ _ restore_port(YlS _ _ _ _ _ _ _ Rx Restore) (YktG _ _ _ _ _ _ _ port_decl(band_modexp Yae x) (YktG _ _ _ _ _ _ _ Yl1e Frames(YktG _ _ _[]_ _ _ Yfud Rows(YktH _ _ _))))).
pose proof(way_table_ok band_tx_rate Yae x[] (Yjj sign_tx)_ E(List.Forall_nil _)pre_seed early_rows Seed early_checked)as Early.
assert(Depth:YcM band_tx_rate Yae x(Ybh depth_rows)).
{ refine(Ywp band_tx_rate Yae x early_rows(strlit "process_message")message_fee Early _).
intros ps p rt Q;assert(Fn:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)))by(vm_compute;reflexivity).
rewrite Fn in Q;injection Q as<- <- <-.
refine(QevT.split_row band_tx_rate sign_tx early_rows YmtX prep_fee launch_fee message_fee Yae start x Rx Once(fun e Re V Me He=>YGH QeoR.lean_rate band_tx_rate e(Yh guestFn_run_precompile)QevS.YmtK ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Me He(QevS.YmtL e(PreGiven e(reached_trans _ _ _ _ _ _ Rx Re))V Me He))Closing(YN _ _(proj1 M)_ _ Rx)_ Gl Early PrepUndo Pairs prep_checked launch_checked message_checked).
intros mk u q Rq;destruct(mk q)eqn:Mk;[left|right;reflexivity].
exact(Yc7 _ _ _ _ _(proj1 M) (reached_trans _ _ _ _ _ _ Rx Rq)Mk). }
assert(Tail:Ybt band_tx_rate Yae x Yjy tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(YaW Yjy u)tail_tx).
{ apply List.Forall_cons.
- refine(QdPb.put_given _ _ _ _ _ _(Quick u(reached_trans _ _ _ _ _ _ Rx Hit)));vm_compute;reflexivity.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YktB _ _ _ _ Hit a). }
pose proof(YBK _ _ _ Special)as ET.
exact(YlJW _ _ _ band_tx_rate Yjy u(YUx _ _[]_ ET(List.Forall_nil _))ET(YktH _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:YcM band_tx_rate Yae x(Ybh create_rows)).
{ refine(Ywp _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;injection L as<- <- <-.
refine(QeoV.prefix_ok 10%nat tail_fee _ _ _ band_tx_rate Yae x(YUx _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok band_tx_rate Yae x[] (Yjj sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ybt band_tx_rate Yae x p(live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Ykt4 as(_&R2&R3&_);destruct Ykt5 as(_&_&_&S4&S5&_).
pose proof(YBK QG.entry_call start Ysn G)as Orig.
assert(Empty:Ykre QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(QdxR.YlmA band_tx_rate start Loops s Rs). }
destruct(Ykpn p)eqn:Sl.
{ pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(QdxR.YlmB band_tx_rate start Loops s Rs). }
pose proof(Yc7 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite Yl8M in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ybt band_tx_rate Yae x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ybh pre_rows)400%nat band_tx_rate Yae x(YUx Yae x tx_loops(Yjj sign_tx)E(YktE _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ybt band_tx_rate Yae x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ybt band_tx_rate Yae x short_exit exit_fee).
{ exact(Ykrf band_tx_rate Yae x[] (Yjj sign_tx) []short_exit exit_fee E(List.Forall_nil _) (YktH _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ybt band_tx_rate Yae x merge_exit(small_exit+merge_byte*d)).
{ eapply Y1S;[refine(paid_seq _ _ _ YbgB short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(merge_base+merge_byte*d)0).
+intros ps body rt H;pose proof Ykt7 as D;rewrite H in D;injection D as ->.
exact(Yri band_tx_rate Yae x merge_program(merge_base+merge_byte*d)ltac:(vm_compute;reflexivity)Cheap).
+vm_compute;reflexivity.
+intros;discriminate.
- unfold small_exit,YbgB;lia. }
eapply Y1S;[refine(paid_seq _ _ _ Ybb merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+intros ps body rt H;pose proof Ykt8 as D;rewrite H in D;injection D as ->;exact Builder.
+vm_compute;reflexivity.
+intros;discriminate.
- change small_entry with(1+(YA Ybb+(low_builder+0)+small_exit)).
unfold Ybb,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ybt c Yae x first_op first_cost).
{ intro c;exact(Ykrf c Yae x[] (Yjj sign_tx) []first_op first_cost E(List.Forall_nil _) (YktH _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:Qeui.Ymsn Yae x).
{ intros pp uu h rr;exact(Hot pp uu h(reached_trans _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(QevY.surcharge_ok band_tx_rate small_entry pre_plain(Yjj sign_tx) (Ybh pre_rows)Yae x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ybt credit_rate Yae x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(YGH band_tx_rate credit_rate z later_op _ ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Mz Hz(Later z Rz Mz Hz)). }
pose proof(Ymq9 credit_rate Yae x first_op later_op first_cost(later_cost+both_bytes*d)first_cost(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QdVh.
Definition both_rate:=credit_rate+both_bytes.
Definition cont_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat)].
Definition cont_flat:=Eval vm_compute in match row_price[] (Yjj Ysn)cont_rows Y4I with Some n=>n|None=>0 end.
Definition both_iteration_flat:=Eval vm_compute in(YA YdC+(Qet1.transaction_paid+cont_flat)).
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma cont_computed:YZ6(row_price[] (Yjj Ysn)cont_rows Y4I)cont_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:QetB.Ymqy start ->List.Forall(YaW QG.entry_call start)Ysn ->Ybt both_rate QG.entry_call start Yae small_flat ->Ybt both_rate QG.entry_call start YdC both_iteration_flat.
Proof.
intros Inputs G P.
refine(QetA.Ymqw both_rate QG.entry_call start cont_flat ltac:(vm_compute;discriminate)Inputs _).
refine(Ykrf both_rate QG.entry_call start[] (Yjj Ysn)cont_rows Y4I cont_flat(YBK _ _ _ G) (List.Forall_nil _)_(some_value _ _ cont_computed)).
exact(YktG _ _ _ _ _ _ _ Ykt9 P(YktH _ _ _)).
Qed.
End Transaction.
Print both_iteration_flat.
Print both_iteration_flat.
End QevZ.
Module Qeva.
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
Import QN QT QQ QaQ Qad QJ QG QaT Qlc QbY QaF1 QiF Qao Qab Qai Qlv.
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
Import QN QT QG QQ QJ Qai Qem Qgc QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcz Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdqv QdJa Qdqr QdtI QdtJ QdtU QdtO.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,YlgH start s ->I s 400000000) /\ (forall s t fuel,YlgH start s ->I s fuel ->reached QG.entry_call start YdC(dec_clock s) ->evaluate(YdC,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*8279+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC flat -> (forall s u,reached QG.entry_call start YdC s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->YdR C s YdC(fixed+rate*u)) ->live_debits start debit ->Ybt C QG.entry_call start Yeb(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(Ylg8 C QG.entry_call start tx_guard YdC(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YD6 YdC eq_refl _ _ Step).
- pose proof(YlgQ _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YA(While tx_guard YdC))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YA(While tx_guard YdC))with 4 in X.
destruct(YldI input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(YkVM s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End Qeva.
Module Qevb.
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
Import QN QT QQ QaQ QJ QG QaT Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qab.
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
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qem Qgc QeN Qcl Qcn Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qem Qgc QeN Qcl Qcn QMv QdJG QdJH QcR Qfl QaP QbM Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdtJ Qeva Qcl Qcn QcR Qaw Qcy Qb6.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdC s ->evaluate(YdC,s)=(None,t) ->mapped s ->has_heap s ->YdR C s YdC b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)YdC flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)Yeb(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdC,s)=(None,t))D M Base U P Flat _ _).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End Qevb.
Module Qevc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qav QT QN QY QQ QbY Qds Qcg QiA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YmtY(p:prog 64):bool:=match p with|Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall k _ f _ _)))=>Ydc k(strlit "written") &&Ydc f(strlit "htab_new") |_=>false end.
Definition YmtZ f:=negb(existsb(Ydc f) (map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";
"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block"])).
Definition Ymta f:=YmtZ f&&negb(existsb(Ydc f) (map strlit["process_checked_system_transaction";"process_general_purpose_requests";
"process_unchecked_system_transaction";"process_transaction";"process_message_call";
"process_create_message";"process_message";"depth0_prepare";"set_delegation"])).
Definition Ymtb(p:prog 64):bool:=match p with|Call(Some(_,Some(tag,_)))f _=>negb(Ydc tag evm_tag||Ymta f) |_=>false end.
Example off_table:forallb(YaD YmtY Ymta)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example catch_table:forallb(YaD Ymtb YmtZ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example catch_root:excludes_site Ymtb YmtZ YdC=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ymtc {F} p(s:state 64 F)q u:code s=Yi ->Ymtb p=false ->child_run p s q u ->alive(fst(evaluate(p,s)))=true ->alive(fst(evaluate(q,u)))=true \/excludes_site YmtY Ymta q=true.
Proof.
intros C Safe Edge;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0);unfold set_var;destruct(evaluate(p,_));auto.
- destruct(evaluate(p,s))as[[[]|]z];cbn;auto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct(Ymta f)eqn:Off.
{ intros;right;exact(YeI _ _ off_table s f args body ls rt C H Off). }
destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[| | | |v|tag exn|ev]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity| |discriminate 1|intros;left;reflexivity].
destruct kind as[[dst[[label[key h]]|]]|];try solve[intro A;left;exact A].
cbn[Ymtb]in Safe;rewrite Off,Bool.orb_false_r in Safe.
apply Bool.negb_false_iff in Safe.
destruct(Yc8 label evm_tag);[subst label|discriminate].
destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;subst;intros;left;reflexivity|].
intro A;left;exact A.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[]|]z]; [discriminate 1|discriminate 1|intros;left;reflexivity|intros;left;reflexivity|intros;left;reflexivity|intro A;left;exact A|discriminate 1|intros;left;reflexivity].
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[]|]z];cbn;auto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false).
{ destruct(bool_decide _)eqn:T;[apply bool_decide_spec in T;contradiction|reflexivity]. }
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2;destruct H3 as[->| ->];auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- destruct H as(vs&Args&Lookup&Tick).
rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,H0.
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.
Theorem Ymtd {F}(row fin s:state 64 F):code row=Yi ->evaluate(YdC,row)=(None,fin) ->reached YdC row(Yh guestFn_set_delegation)s ->alive(fst(evaluate(Yh guestFn_set_delegation,s)))=true.
Proof.
intros Code Run At.
assert(I:forall p u,reached YdC row p u ->alive(fst(evaluate(p,u)))=true \/excludes_site YmtY Ymta p=true).
{ intros p u R;induction R as[|a x b y R IH Edge].
- rewrite Run;left;reflexivity.
- pose proof(YN _ _ Code _ _ R)as C.
destruct IH as[A|X].
+exact(Ymtc _ _ _ _ C(YaR _ _ catch_table _ _ _ _ Code catch_root R)Edge A).
+right;exact(Yy5 _ _ off_table _ _ _ _ C Edge X). }
destruct(I _ _ At)as[A|X];[exact A|].
change(false=true)in X;discriminate.
Qed.
  Lemma Ymte {F} root(start row fin x:state 64 F)body C n:code row=Yi ->reached root start YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row body x -> (forall s,reached root start(Yh guestFn_set_delegation)s ->mapped s ->has_heap s ->Ycl C s(Yh guestFn_set_delegation)n) ->Ybt C body x(Yh guestFn_set_delegation)n.
Proof.
intros Code Site Run Seen Price s At M H r t k E Nt W.
pose proof(reached_trans _ _ _ _ _ _ Seen At)as Within.
pose proof(Ymtd row fin s Code Run Within)as Live.
rewrite E in Live;cbn[fst]in Live.
destruct(Price s(reached_trans _ _ _ _ _ _ Site Within)M H r t k E Nt W Live)as[Cost Heap].
unfold owed;rewrite(YkZ3 r Live);auto.
Qed.
End Qevc.
Module Qevd.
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
Import Qat Qa9 QaQ Qfk QaM QY QJ Qab QQ Qak QvP Qh5 Qaf.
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
Import Qsj QlT Qyj Qaw QGg QFF QSB QvG QY.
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
Import QG QN QQ QaM QcJ Qak QJ Qab Qaw Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QG QN QJ Qaf QaT Qat Qas Qab ProtectedGlobal Qaw QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv Qb3E QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QgW QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qcl Qcn QcR Qej Qcy Qb6 QdPa QY QdOu QdOv QdOt QdOy QdpI Qcg QdPO Qjq QjS Qfl QdPV Qak QbY QFv QdPb QdSd QdW4 QdW5 QdWn QdWp Qvu QdWx QCZ QdWz Qdz9 QrC QdXD QdWB QKA QrL QdVh QeoK Qdpt QdqD QdqF QdqS QeoQ Qdqc Qeun Qdqf Qdqj QesZ.
Import QdVh QevZ Qevb Qdqs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qcy Qb6 QdJZ Qcn.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Definition row_fee:=Eval vm_compute in Qet9.row_fee both_rate small_flat.
Print row_fee.
Import Qev3.
Definition frame_input:=covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall row fin sys,reached QG.entry_call start YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row Yae sys ->(Ybt 485000000000 Yae sys(Yh guestFn_run_frames)joint_frames_total/\ Qeu2.Ymrd start/\Ybt 485000000000 Yae sys FrameIterationWork.YR YmtX))).
Definition Ymtf:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)s ->mapped s ->has_heap s ->QiA.Ycl band_tx_rate s(Yh guestFn_set_delegation)YmtW).
Section FromFrames.
Hypothesis Ordinary:Ymtf.
Hypothesis Low:frame_input.
Theorem tx_frame_seed:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in(forall row fin sys,reached QG.entry_call start YdC row ->evaluate(YdC,row)=(None,fin) ->reached YdC row Yae sys ->(Ybt band_tx_rate Yae sys(Yh guestFn_run_frames)joint_frames_total/\ Qeu2.Ymrd start/\Ybt band_tx_rate Yae sys FrameIterationWork.YR YmtX)) /\ (forall s,reached QG.entry_call start(Yh guestFn_set_delegation)s ->mapped s ->has_heap s ->QiA.Ycl band_tx_rate s(Yh guestFn_set_delegation)YmtW)).
Proof.
intros A C;refine(Ya8 _ _ _(Yab _ _ Low Ordinary)).
intros input ctxt s0 k(R&D);split;[|exact D].
intros row fin sys Root Run Site.
destruct(R row fin sys Root Run Site)as[Frames[Once Close]].
split;[|split;[exact Once|]].
- intros s Re M H;refine(YGH 485000000000 band_tx_rate s _ _ _ _ M H(Frames s Re M H));vm_compute;[discriminate|reflexivity].
- intros s Re M H;refine(YGH 485000000000 band_tx_rate s _ _ _ _ M H(Close s Re M H));vm_compute;[discriminate|reflexivity].
Qed.
Theorem warm_tx_paid:YjL YFC YE1 ->YK2 ->normal_rows both_rate row_fee.
Proof.
intros G Bl;assert(D:Yksu)by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _(Yab _ _ QevW.YmtR(Yab _ _ Ye5 QetB.Ymqz))Ycn)YlcU) (YlcN Ycn Yei))(Yab _ _(Ykry G Bl)(Yab _ _(Yab _ _ covered_row_counts Qdq4.Ylbr)(Yab _ _(Yab _ _ covered_receipt(Yab _ _ QdXh.state_restore_covered(Yab _ _ QeoS.Ymja(Yab _ _ Qetz.Ymrb(Yab _ _ Qeuk.transaction_pairs(QrL.Ykh0(Yh guestFn_run_precompile) (QrL.Ykgz _ _ _ G)Qeul.Ymst Bl))))))(Yab _ _(transaction_merge_work Ycn Yei)(Yab _ _(QesZ.low_heap_delta band_tx_rate ltac:(vm_compute;discriminate))(Yab _ _(Yab _ _(transaction_merge_delta Ycn Yei)D)(Yab _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k(((((Ac&Setup&Inputs) &Facts) &Destroy) &Log) & (L&_) & (Counts&WarmLoops) & (Receipt&Undo&Quick&Rollback&PairInputs&PreGiven) &Merge&Bld& (Mrg&Dels) & (Frames&Rows) &Sweep).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
unfold start_setup in Setup;pose proof(Yaa _ _ _ Setup)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros row fin Site Run Map Heap.
assert(InnerL:List.Forall(YaW YdC row)Ysn).
{ refine(List.Forall_impl _ _ L);intros a;exact(YktB _ _ _ _ Site a). }
assert(Pay:Ybt both_rate YdC row Yae small_flat).
{ intros x Seen Mx Hx;pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Rx;refine(YldC credit_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M Ac PreGiven(Qeui.Ymso _ M B U P) (fun x R=>YkV9 _ x 0 M B U P(N.le_0_l _)R)L Counts(tx_loops_ok _ M WarmLoops Counts Dels L Log)Receipt Undo(fun s Re Ms Hs=>YGH QeoR.lean_rate band_tx_rate s(Yh guestFn_state_restore)Qeu5.reef_fee ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Ms Hs(Qeu5.reef_restore _ _ k Setup M s Re Ms Hs))Quick Merge Sweep x Rx(Qevc.Ymte _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Site)Site Run Seen Rows)Mx Hx(Destroy x Rx) (Frames row fin x Site Run Seen) (fun p R=>Rollback x p Rx R) (fun s en R=>PairInputs x s en Rx R)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(Ycw 1 z)(Yg3 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(Ycw 1 z)(Yg3 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j). }
exact(Qet9.row_paid _ row fin both_rate small_flat M B U P Site Run(fun _ _=>Inputs row Site)Heap ltac:(vm_compute;discriminate)Pay).
Qed.
End FromFrames.
End Qevd.
Module Qeve.
Import Base.
Import Qcn QmN Qfl QrL QFv Qjq.
Lemma Ymtg:YjL YFC YE1 ->YK2 ->Qevd.frame_input.
Proof.
intros A C.
refine(Ya8 _ _ _(Yab _ _(Qev3.joint_frames_hold QdyX.first_heads_database A C) (QevU.YmtP _ _(QelS.Ymbf QdyX.first_heads_database QsT.YwR(Qsp.YkhR(QrL.Ykgz FrameIterationWork.YR _ _ A)C))))).
intros input ctxt s0 k(R&Once&Dear);cbv zeta;intros row fin sys Root Run Site.
exact(conj(R row fin sys Root Run Site)(conj Once(Dear row fin sys Root Run Site))).
Qed.
End Qeve.
Module Qevf.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qak Qem QeN.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz QeG Qa3 QaQ QoL QdH QFO QAv QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qcl Qcn Qa2 Qjq Qdx Qcz Qcg Qoq.
Open Scope N_scope.
Import ListNotations.
Import QrL Qsp QFv QGP QKa QeW Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QsT QKA QFL Qdxb.
Import QbY.
Definition small_round:=Eval vm_compute in N.max QefJ.push_price((Qeff.span_price+2)/3).
  Definition last_round:N:=0.
Definition frame_deposit:=Eval vm_compute in QelF.YmbC+last_round.
Definition read_fee:=Eval vm_compute in N.max Qen1.short_price QenF.YmiH.
Definition paired_fee:=Eval vm_compute in(QenV.pair_bound+frame_deposit+44997)/44998.
Definition unit_fee:=Eval vm_compute in N.max paired_fee(N.max(N.max((QenF.YmiG+4997)/4998) (N.max((small_round*3+1)/2) ((QelT.Ymbg+4)/5))) (N.max((N.max read_fee(N.max small_round QenF.YmiH+frame_deposit)+97)/98) (N.max((QedI.Ylta+97)/98) ((Qel4.whole_price+frame_deposit+10997)/10998)))).
Lemma expanded:YkR Yfd ->covered_starts(fun _ _ s0 k=>Qefd.hash_split QG.entry_call(set_clock k s0)lean_rate small_round).
Proof.
intro G;refine(Ya8 _ _ _(Yab _ _(Qefj.Yly0 G) (Qefe.Ylxr G))).
intros input ctxt s0 k(Rows&Quick);split.
2:{ assert(Q:QefJ.push_price<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:Qeff.span_price<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Definition joint_frames_total:=Eval vm_compute in YlmK QeaU.Ylpo Yz9(unit_fee*(Yz9+98)+last_round).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt lean_rate Yae sys(Yh guestFn_run_frames)joint_frames_total).
Lemma read_hold:Qdlz.first_heads_code ->YkR Yfd ->covered_starts(fun _ _ s0 k=>QejA.read_split QG.entry_call(set_clock k s0)lean_rate read_fee).
Proof.
intros First G;refine(Ya8 _ _ _(Qen8.short_price_given First YwR G)).
assert(Le:Qen1.short_price<=read_fee)by(vm_compute;discriminate).
intros input ctxt s0 k R s t j b i At M H Run W NC Nd Tags Op.
exact(N.le_trans _ _ _(R s t j b i At M H Run W NC Nd Tags Op) (proj1(N.add_le_mono_r _ _ _)Le)).
Qed.
Theorem joint_frames:Qdlz.first_heads_code ->YkR Yfd ->joint_frames_paid.
Proof.
intros First G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->Ybt lean_rate Yae sys(Yh guestFn_run_frames) (YlmK QeaU.Ylpo Yz9(unit_fee*(Yz9+98)+last_round)))).
refine(QejB.live_frames_last QelT.Ymbg lean_rate small_round unit_fee frame_deposit last_round QeaU.Ylpo QenV.pair_bound read_fee QenF.YmiG QenF.YmiH QedI.Ylta Qel4.whole_price QelF.YmbC _ _ _ _ _ _ _ _ _ _ _(QenV.lower_split_given First YwR G) (read_hold First G) (QenX.poor_split_rounds YwR G) (Qegn.poor_split_rounds YwR G) (Qego.YlzM YwR G) (Qegy.Ylzw YwR G) (QelF.YmbD YwR G)_(QelT.selfish G) (QelT.hashed G) (expanded G) (QeaU.Ylps YwR G) (QedI.Ylte YwR G) (Qel4.YmaH YwR G));vm_compute;try discriminate.
all:match goal with|- ?g=>idtac g end.
Qed.
  Theorem joint_frames_hold:Qdlz.first_heads_code ->YjL YFC YE1 ->YK2 ->joint_frames_paid.
Proof. intros First A C;exact(joint_frames First(YkhR(Ykgz YR _ _ A)C)). Qed.
End Qevf.
Module Qevg.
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
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl QaP QbM.
Import Qcz Qwb QJ Qff.
Import QjS Qjq QlB QeC FrameIterationWork.
Import Qhf Qkw Qoq Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap QN QQ Qao Qay Qa7 Qum Qbc QbM QaF Qab.
Import QbS QrF QIm QrL Qsp QIL.
Import QBd Qcm Qcz Qds Qfo Qcg QEz QF2 Qcl Qcn Qsa Qxq QDg QFL QUc QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import QxV.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QiA Qxq QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 QaQ QAa QoL QQ QdH QFO QAv QAZ QfW QyS Qee QCY.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qgr QeW QcJ QN QaH Qao Qay.
Import QJ Qbc QbS FrameIterationWork Qcm QlP.
Import QaP Qzk Qfl Qcl Qcn QwT QuZ Qa2 QjS Qjq Qdx Qcz Qcg Qff Qoq QlB.
Import QrL Qsp QGP QeW Qff Qsa QKA QLy QFL QUc.
Import QKB Qt1 Qhc QmY.
Import Base.
Import Qao QN QT QQ Qds QeC Qhc Qfo QmY Qkw QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Q3m.
Import QeaY.
Import Qao Qay QbM Qbc Qgz QlP QN QT QaP Qf0 QJ Qds Qhc QmY Qkw QwT QjS Qcl Qcn Qfl QrF QBT QQ Qjq Qcz Qcg Qvu Qhf Qfo QeC.
Import QaF FrameIterationWork Qcm Qab.
Import QlB.
Import QBd QyD Qeac QebJ QlQ Qeae QFL Qeaa Qeab.
Import QebM Qdxp.
Import QwT.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition whole_ranges:list rng:=[(84,84);(85,85)].
Import QejI.
Definition whole_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(QejE.twin_store_row::QejE.push_load_row::QejW.create_deep_row::copy_high T X P))whole_ranges.
Definition whole_flat:=Eval vm_compute in match whole_most with Some n=>n|None=>0 end.
Lemma whole_checked:YdF whole_most whole_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition whole_price:=Eval vm_compute in 139+whole_flat.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known YbL walk awalk lwalk op_rows op_loops Yel YfW fold_live grow.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YaW root start)more_extras.
Hypothesis Pre:Yb2 lean_rate root start(Ydy few_pre).
Hypothesis Hot:QdzB.YoS Q9E.rate root start(Qff.Ybh Q9E.rows).
Hypothesis Cr:List.Forall(Ybs lean_rate root start) [QejW.create_deep_row].
Hypothesis Ld:List.Forall(Ybs lean_rate root start) [QejE.push_load_row].
Hypothesis Store:List.Forall(Ybs lean_rate root start) [QejE.twin_store_row].
Lemma whole_alive(s:state 64 F)a:List.In a whole_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->Ycl lean_rate s dispatcher whole_flat.
Proof.
intros Ia Site M H Kn.
destruct(YD4 _ _ _ a(YdT _ _ whole_checked)Ia)as(j&Q&Le).
exact(YiT _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (List.Forall_cons _(List.Forall_inv Store) (List.Forall_cons _(List.Forall_inv Ld) (List.Forall_cons _(List.Forall_inv Cr) (copy_high_hold root start Given Pre Hot))))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem whole_round s t k b0 i0:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k -> ~YbS s t k ->List.In(w2n b0) [84;85] ->YvB s t b0 i0 ->k+lean_rate*room t<=whole_price+lean_rate*room s.
Proof.
intros At M Heap Run W NC In0 Op0.
destruct(YdS _ s t None YYS M Heap Run eq_refl)as[Down Ht].
destruct(Ym9 s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybp(YaZ s)pc)in*;set(entry:=Ya2 at_call(w2w b))in*.
destruct(YhL at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yj t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YMb YA 3 _ _ YW8(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yj t)<=room z);rewrite Same;exact(proj1(YdS _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None Y1v Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
assert(Eb:w2n b=w2n b0).
{ destruct Op0 as(p0&P0&F0&_);exact(QuZ.YiD s pc p0 b b0 Pc P0 Byte F0). }
pose proof(In0)as Rg;rewrite<-Eb in Rg.
assert(Pick:exists a,List.In a whole_ranges/\insideb a(w2n b)=true).
{ cbn[List.In]in Rg;destruct Rg as[H|[H|[]]];rewrite<-H;[exists(84,84)|exists(85,85)];(split;[unfold whole_ranges;cbn[List.In];tauto|reflexivity]). }
destruct Pick as(a&Ia&Ha).
pose proof(Yk6 root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yjn root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(Yc8 y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,Ya2 in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(Ykdp a _ Ha). }
destruct(whole_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change whole_price with(139+whole_flat);lia.
Qed.
End Round.
Theorem whole_given:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->covered_starts(fun _ _ s0 k=>QedI.Yltb QG.entry_call(set_clock k s0)lean_rate whole_price).
Proof.
intros Sm Given.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qeaw.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Q9E.environment(Yab _ _(Qel3.YmaF Sm Given) (Yab _ _(QejH.push_load_in_rounds Sm Given) (QejH.twin_store_in_rounds Sm Given)))))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Cr&Ld&St)s t j b i At M Heap Run W NC _.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(whole_round YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (Cr s t At Run) (Ld s t At Run) (St s t At Run)s t j b i(reached_root _ _)M Heap Run W NC).
Qed.
  Theorem Ymth:YmP YR(Yh guestFn_destroy_storage)YiL ->YkR Yfd ->covered_starts(fun _ _ s0 k=>Qefd.whole_split QG.entry_call(set_clock k s0)lean_rate Qel4.whole_price).
Proof.
intros Sm Given.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Given Qeaw.done_pairs_hold) (Yab _ _ Sm scratch_inside_rounds)) (Yab _ _ Q9E.environment(Yab _ _(Yab _ _(Qel3.YmaF Sm Given) (Qel3.YmaG Sm Given)) (Yab _ _(QejH.push_load_in_rounds Sm Given) (QejH.twin_store_in_rounds Sm Given)))))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E& (Cr&Tw) &Ld&St)s t j b i At M Heap Run W.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(Qel4.whole_round YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (List.Forall_cons _(List.Forall_inv(Cr s t At Run)) (Tw s t At Run)) (Ld s t At Run) (St s t At Run)s t j b i(reached_root _ _)M Heap Run W).
Qed.
End Qevg.
Module Qevh.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab QHs.
Import Qjc SiteTracker.
Import Basic.
Import Qaw Qem QeN Qso Qwq QsZ Qd9.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QfY Qiq QT Qkz Qvr QaF QeG Qa3 Qam Qah QaQ QAa QoL QQ QdH QFO QFT QHl QHm QGW QFK QFP QDn QHn QG8 QGn QFQ QAv QAZ QfW QyS Qgs Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAk QBO Qgr QeW QcJ QoX Qsm QzJ QN QEG QE7 QGh QGT QgB QaH Qao Qay.
Import QJ QbS FrameIterationWork Qcm.
Import QGY QaP Qzk Qfl Qcl Qcn QcR Qej Qcc QuZ QqR QEy Qar Qa2 QFR QGU QHQ Qdx Qcz Qcg Qff QHI QIO QrP QsJ.
Import QrP QsJ.
Open Scope N_scope.
Import ListNotations.
Import Qnv QGP QKa QeW.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qff QdUO QdUR QdUX QeaX Qdxl Qdxb Qefd.
Import Qefk QbY.
Import Qnv QdUM QdUN QWw QdUO QdUR QdUW QdUX Qdxe Qdxi Qdxl.
Import Qbp Qap Qbu.
  Theorem Ymti input ctxt s0 k rate cheap five paired middle kill opening high made clean dear deposit last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YjWS(set_clock(k+3)s0)1 ->Y0Q QG.entry_call start ->cheap*3<=dear*2 ->five<=dear*5 ->paired+deposit<=dear*44998 ->Qegn.poor_round_fee<=cheap ->N.max middle(N.max cheap opening+deposit)<=dear*98 ->high<=dear*98 ->made<=dear*10998 ->made+deposit<=dear*11000 ->clean+last<=deposit ->hash_split QG.entry_call start rate cheap ->dual_split QG.entry_call start rate five ->self_shallow QG.entry_call start rate five ->139+Qegs.create_cheap<=cheap ->opening<=middle ->kill<=dear*4998 ->Qegz.focused_split QG.entry_call start rate paired kill opening ->QejA.read_split QG.entry_call start rate middle ->Qej9.poor_split QG.entry_call start rate Qegn.poor_round_fee ->Qegn.poor_split QG.entry_call start rate Qegn.poor_round_fee ->Qego.YlzL QG.entry_call start rate Qegn.poor_round_fee -> (Qegy.YO8 5 Qegy.self_codes QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 30 Qegy.Ylzo QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 3 Qegy.Ylzn QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 2 Qegy.Ylzp QG.entry_call start rate Qegn.poor_round_fee) -> (forall s t j,reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=clean+rate*room s) ->QedI.Yltb QG.entry_call start rate high ->whole_split QG.entry_call start rate made ->Qdxb.paid_rounds QG.entry_call start(money dear deposit last)rate.
Proof.
intros D start Prem Pay Lm1 Lm2 Lmp Lm4 Lm5 Lm6 Lm7 Lm7b Lm8(Move&Split)Hash30 Five Cc OpenMiddle Killed Medium Readers Light Bare Thin(Self5&Hash29&Copy3&Blob2)CleanPrice Done Create s t c q j At0 M Act Tick Pot Open Heap Run Act' W.
pose proof At0 as At.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
destruct Open as(c' &l&bal&Pot' &Fs&Status& ->);pose proof(YHY s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Loss:forall m' g,m'+g<=c ->dear*m'+dear*g<=dear*c)by(intros m' g A;rewrite<-N.mul_add_distr_l;apply N.mul_le_mono_l;exact A).
assert(More:deposit*N.of_nat(Datatypes.S l)=deposit*N.of_nat l+deposit)by(rewrite Nat2N.inj_succ,N.mul_succ_r;reflexivity).
assert(Stays:forall m' g Q,Yfx t m' ->frames t l ->bal=last ->m'+g<=c ->Q<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat l+last),Q;pose proof(Loss m' g A).
split;[exists m',l,last;auto 6|split;[lia|exact W']]. }
assert(Opens:forall m' g Q,Yfx t m' ->frames t(Datatypes.S l) ->bal=last ->m'+g<=c ->Q+deposit<=dear*g ->j+rate*room t<=Q+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros m' g Q Pq Fq Eb A B W';exists(dear*m'+deposit*N.of_nat(Datatypes.S l)+last),Q;pose proof(Loss m' g A).
split;[exists m',(Datatypes.S l),last;auto 6|split;[lia|exact W']]. }
assert(Iter:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
assert(Iter0:reached QG.entry_call start YR(dec_clock s))by(eapply reached_child;[exact At0|exact(while_body_run _ _ _ v G NZ Tick)]).
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjTV 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjTS).
assert(Run':evaluate(YR,dec_clock x)=(None,y))by(rewrite Dx;apply YOY;[exact Run|discriminate]).
assert(On:Yam Yap x=true)by(apply YS7;[exact Act|lia]).
assert(On':Yam Yap y=true)by(apply YS7;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yce x)by(rewrite Up;exact(YjTZ 3 _ _ _ _ At)).
destruct(YPY _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
assert(Ty:1<clock y)by(change(1<clock t+3);lia).
destruct(Above top Top y(Qbp.prefix_next _ _ _ Pre On Run')On' Ty)as(_&By).
assert(Shallow:~deep t)by exact(next_stack _ y By).
pose proof(YjWT _ _ Prem)as Drops.
assert(Arena:YZ x).
{ destruct Drops as(_&U&P&_).
exact(Yme(set_clock(k+3)s0)x Yce(1+1)Mu(Qaw.Yaa _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
destruct(Split _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
assert(Fx:frames x l)by exact(YQE s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YQE y t i eq_refl eq_refl)).
destruct(Yaz YA YR(dec_clock x))as(j2&W2).
destruct(classic(YbS(dec_clock x)y j2))as[Clean|NC2].
{ destruct(Ykfj input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YCd x _ _ Fx Fa)as ->.
exists(dear*m+deposit*N.of_nat l'+last),clean;split;[exists m,l',last;pose proof(Back _ Fb);auto 6|split].
{ pose proof(Loss m 0 ltac:(lia))as Lo;rewrite Nat2N.inj_succ,N.mul_succ_r;lia. }
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(Yket 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(Ykfk 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=last).
{ destruct Status as[B|(_&C)];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YEO _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(YgL s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock s))pc)Yar=Some(ValWord(w2w b)) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLh;exact Pc|].
rewrite Dx;change(Ybp(YaZ(more 3(dec_clock s)))pc)with(more 3(Ybp(YaZ(dec_clock s))pc));rewrite YLh;exact Fetch. }
pose proof(Ykfg input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2)as Level.
assert(Cheap:j+rate*room t<=cheap+rate*room s ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intro Low;destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- refine(Stays m 1 cheap Pm(Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Low);lia.
- pose proof(YCd x _ _ Fx Fa)as<-.
refine(Opens m2 98 cheap(YkP 3 t m2 Pm2) (Back _ Fb)Funded _ _ Low);lia. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[exact(Cheap Low)| |contradiction].
assert(Whole:List.In(w2n b)[84;85] ->j+rate*room t<=high+rate*room s).
{ intro Wb;exact(Done _ _ _ b i Iter0 M Heap Run W NC Shallow Wb Op). }
assert(Making:List.In(w2n b)whole_bytes ->j+rate*room t<=made+rate*room s).
{ intro Wb;exact(Create _ _ _ b i Iter0 M Heap Run W NC Wb Op). }
assert(Which:w2n b=74 \/(w2n b=94 \/w2n b=55 \/w2n b=57 \/w2n b=62) \/w2n b=92 \/w2n b=32 \/List.In(w2n b)[71] \/List.In(w2n b)[93] \/List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[symmetry in H;solve[auto 20]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
destruct(classic(Ylxp(w2n b) (dec_clock s)))as[(Call&Check)|Dry].
{ destruct(Qeey.YlwV input ctxt s0 k 1 s t c pc b D Tick Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Call Pc2 Fetch2 Check)as(m3&l' &Fa&Fb&Pm3&Deep).
pose proof(YCd x _ _ Fx Fa)as<-.
refine(Opens m3 44998 paired(YkP 3 t m3 Pm3) (Back _ Fb)Funded Deep _ _).
- lia.
- exact(proj1(Medium _ _ _ b i Iter M Heap Run W NC Shallow ltac:(unfold focal_bytes;cbn[List.In];lia)Op)). }
assert(Mid:List.In(w2n b)[241;242;244;250;49;63;59;60;71;93;92] ->j+rate*room t<=middle+rate*room s).
{ intro Wb;destruct(classic(List.In(w2n b)[241;242;244;250]))as[Cb|Other].
- pose proof(proj2(proj2(Medium _ _ _ b i Iter M Heap Run W NC Shallow ltac:(unfold focal_bytes;cbn[List.In]in Cb|-*;lia)Op)Dry)Cb)as OpenBound.
exact(N.le_trans _ _ _ OpenBound(proj1(N.add_le_mono_r _ _ _)OpenMiddle)).
- refine(Readers _ _ _ b i Iter M Heap Run W NC Shallow _ Op);cbn[List.In]in Wb,Other|-*;lia. }
assert(KillSpare:List.In(w2n b)(List.map snd Qej9.poor_codes) ->Qeh0.Ylzx x ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Wb(ev&rec&Al&Fr&Gap&Less');apply Cheap.
assert(Poor':Qeh0.Ylzx(dec_clock s)).
{ exists ev,rec;exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Less'))). }
pose proof(Light _ _ _ b i Iter M Heap Run W NC Wb Op Poor')as Small;change(room(dec_clock s))with(room s)in Small;lia. }
assert(Spare:List.In(w2n b)(List.map snd Qegn.poor_codes) ->QrP.YLl x ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros Wb(ev&rec&Al&Fr&Gap&Less');apply Cheap.
assert(Poor':QrP.YLl(dec_clock s)).
{ exists ev,rec;exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Less'))). }
pose proof(Bare _ _ _ b i Iter M Heap Run W NC Wb Op Poor')as Small;change(room(dec_clock s))with(room s)in Small;lia. }
assert(Tiny:forall lim codes,Qegy.YO8 lim codes QG.entry_call start rate Qegn.poor_round_fee ->List.In(w2n b)(List.map snd codes) ->Qegp.YlzN lim x ->exists p' h,money dear deposit last t p' /\p'+h<=dear*c+deposit*N.of_nat l+bal/\j+rate*room t<=h+rate*room s).
{ intros lim codes Rule Wb(ev&rec&Al&Fr&Gap&Less');apply Cheap.
assert(Short':Qegp.YlzN lim(dec_clock s)).
{ exists ev,rec;exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Less'))). }
pose proof(Rule _ _ _ b i Iter M Heap Run W NC Wb Op Short')as Small;change(room(dec_clock s))with(room s)in Small;lia. }
destruct Which as[Read|[Read|[Read|[Read|[Read|[Read|[Read|[Kill|[In2|[Which|Which]]]]]]]]]].
- clear Mid.
assert(Self:j+rate*room t<=cheap*3+rate*room s).
{ destruct(Move _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegq.YlzX input ctxt s0(k+3)x y c j2 pc b D Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 2(cheap*3) (YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*exact(Tiny 2 _ Blob2 ltac:(rewrite Read;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- clear Mid.
assert(Self:j+rate*room t<=cheap*3+rate*room s).
{ destruct(Move _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegp.YlzR input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 3(cheap*3) (YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*exact(Tiny 3 _ Copy3 ltac:(destruct Read as[H|[H|[H|H]]];rewrite H;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(rewrite Read;cbn[List.In];lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegt.Ylze input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 100 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*exact(Spare ltac:(rewrite Read;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- clear Mid.
assert(Self:j+rate*room t<=6*five+rate*room s).
{ destruct(Hash30 _ _ _ Iter M Heap Run W Shallow(memory_head_more _ s Bank Arena))as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
unfold QefP.hash_skip in I2;cbn[List.In]in I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegp.YlzS input ctxt s0(k+3)x y c j2 pc b D Arena Rise On Run' Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 30(6*five) (YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*exact(Tiny 30 _ Hash29 ltac:(rewrite Read;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Read in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
assert(Self:j+rate*room t<=five+rate*room s).
{ destruct(Five _ _ _ Iter M Heap Run W Shallow)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(YiD(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
cbn[List.In]in Read,I2;lia. }
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegp.YlzQ input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 5 five(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Self);lia.
*exact(Tiny 5 _ Self5 ltac:(cbn[List.In]in Read;destruct Read as[Read|[]];rewrite<-Read;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegt.Ylzd input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*exact(Spare ltac:(cbn[List.In]in Read;destruct Read as[Read|[]];rewrite<-Read;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qegt.Ylzc input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 98 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*exact(Spare ltac:(cbn[List.In]in Read;destruct Read as[Read|[Read|[Read|[Read|[]]]]];rewrite<-Read;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in Read,Mem;lia.
- clear Mid;pose proof(proj1(proj2(Medium _ _ _ b i Iter M Heap Run W NC Shallow ltac:(rewrite Kill;unfold focal_bytes;cbn[List.In];lia)Op)Dry))as Mid.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(Qeh0.Ylzz input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 Kill Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*refine(Stays m3 4998 kill(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
*exact(KillSpare ltac:(rewrite Kill;vm_compute;tauto)Off).
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold Yso in Mem;cbn[List.In]in Mem;lia.
- pose proof In2 as Wb.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+pose proof(Back _(YjE _ x y l Bank Stay Fx))as Kept.
destruct(QrP.Ykep input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(Yoo 3 s c Pot)W2 NC2 In2 Pc2 Fetch2)as[(m3&Pm3&Deep)|Poor].
*refine(Stays m3 98 high(YkP 3 t m3 Pm3)Kept Funded _ _(Whole Wb));lia.
*apply Cheap.
assert(Poor':QrP.YLl(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Less');exists ev,rec.
exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Less'))). }
pose proof(Thin _ _ _ b i Iter M Heap Run W NC In2 Op Poor')as Small;change(room(dec_clock s))with(room s)in Small;lia.
+exfalso;pose proof(YiD(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold Yso in Mem;cbn[List.In]in In2,Mem;lia.
- assert(Wb:List.In(w2n b)whole_bytes)by(unfold whole_bytes;cbn[List.In];destruct Which as[H|H];rewrite H;auto 6).
destruct(Qegr.created_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+refine(Stays m3 10998 made(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _(Making Wb));lia.
+pose proof(YCd x _ _ Fx Fa)as<-.
refine(Opens m3 11000 made(YkP 3 t m3 Pm3) (Back _ Fb)Funded _ _(Making Wb));lia.
+apply Cheap.
assert(Poor':Qegr.YlzY(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(YrJ x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(Qegs.poor_create_round input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(Qegv.called_level input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter(Yoo 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+refine(Stays m3 98 middle(YkP 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx))Funded _ _ Mid);lia.
+pose proof(YCd x _ _ Fx Fa)as<-.
assert(O:j+rate*room t<=opening+rate*room s).
{ apply(proj2(proj2(Medium _ _ _ b i Iter M Heap Run W NC Shallow ltac:(unfold focal_bytes;cbn[List.In];lia)Op)Dry));cbn[List.In];lia. }
refine(Opens m3 98 opening(YkP 3 t m3 Pm3) (Back _ Fb)Funded _ _ O);lia.
+exact(Spare ltac:(destruct Which as[[H|H]|[H|H]];rewrite H;vm_compute;tauto)Off).
Qed.
Theorem system_frames five rate cheap dear deposit last terminal paired middle kill opening high made clean:cheap*3<=dear*2 ->five<=dear*5 ->paired+deposit<=dear*44998 ->Qegn.poor_round_fee<=cheap ->N.max middle(N.max cheap opening+deposit)<=dear*98 ->high<=dear*98 ->made<=dear*10998 ->made+deposit<=dear*11000 ->clean+last<=deposit ->opening<=middle ->kill<=dear*4998 ->covered_starts(fun _ _ s0 k=>Qegz.focused_split QG.entry_call(set_clock k s0)rate paired kill opening) ->covered_starts(fun _ _ s0 k=>QejA.read_split QG.entry_call(set_clock k s0)rate middle) ->covered_starts(fun _ _ s0 k=>Qej9.poor_split QG.entry_call(set_clock k s0)rate Qegn.poor_round_fee) ->covered_starts(fun _ _ s0 k=>Qegn.poor_split QG.entry_call(set_clock k s0)rate Qegn.poor_round_fee) ->covered_starts(fun _ _ s0 k=>Qego.YlzL QG.entry_call(set_clock k s0)rate Qegn.poor_round_fee) ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Qegy.YO8 5 Qegy.self_codes QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 30 Qegy.Ylzo QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 3 Qegy.Ylzn QG.entry_call start rate Qegn.poor_round_fee/\Qegy.YO8 2 Qegy.Ylzp QG.entry_call start rate Qegn.poor_round_fee) ->cleanup_bound rate clean ->139+Qegs.create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>Qefd.self_shallow QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qefd.dual_split QG.entry_call(set_clock k s0)rate five) ->covered_starts(fun _ _ s0 k=>Qefd.hash_split QG.entry_call(set_clock k s0)rate cheap) ->Yyx rate YR terminal ->covered_starts(fun _ _ s0 k=>QedI.Yltb QG.entry_call(set_clock k s0)rate high) ->covered_starts(fun _ _ s0 k=>Qefd.whole_split QG.entry_call(set_clock k s0)rate made) ->Yyx rate(Yh guestFn_run_frames) (YlmK terminal YFk(dear*(YFk+98)+last)).
Proof.
intros Q1 Q2 Qp Q4 Q5 Q6 Q7 Q7b Q8 Q9 Q10 Med Read Light Few Thin Tiny Cl Cc Old Hash Split Dear Done Create.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5(Yab _ _(Yab _ _ Split(Yab _ _ Hash Old)) (Yab _ _(Yab _ _(Yab _ _ Med(Yab _ _ Read Light)) (Yab _ _ Few(Yab _ _ Thin Tiny)))Cl)))(Yab _ _(Yab _ _(Yab _ _ Dear(Yab _ _ Done Create))Ykfl) (Yab _ _ Ycn(Ykev _ 3(Yab _ _ Ycn Yei)))))).
intros input ctxt s0 k((D& (Rounds&HashRows&OldRows) & ((Medium&Rs&Ls) &Spare&Scant&Shorts) &Clean) & ((Row&Fin&Make) &Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold Yef in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(Map0&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(Ykeu input ctxt s0(k+3)D Meter Checked)as Prem.
refine(YlmL _ _(money dear deposit last)terminal rate _ _ Row _ _ _ _).
- intros s t n R;exact(Pay s t n R).
- intros s u n p j R;refine(Ymti input ctxt s0 k rate cheap five paired middle kill opening high made clean dear deposit last D Prem Pay Q1 Q2 Qp Q4 Q5 Q6 Q7 Q7b Q8 Rounds HashRows OldRows Cc Q9 Q10 Medium Rs Ls Spare Scant Shorts _ _ _ s u n p j R).
+intros a b i Reach Run Map Has Step;exact(Clean a b i Reach Run Map Has Step).
+exact Fin.
+exact Make.
- intros s t q Me G;exact(money_data dear deposit last s t q Me G).
- intros h At M;destruct(Fund h At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
pose proof(YHY h _ _ G P)as ->.
assert(A:deposit<=dear*98)by lia.
pose proof(N.mul_le_mono_r _ _(N.of_nat l)A)as A1;rewrite<-N.mul_assoc in A1.
assert(A2:dear*(m+98*N.of_nat l)<=dear*(YFk+98))by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l in A2 at 1.
exists m,(dear*m+deposit*N.of_nat l+last);(split;[exact G|split;[exact B|split;[|lia]]]).
exists m,l,last;auto 6.
Qed.
End Qevh.
Module Qevi.
Import QhD Qgp Qcs QzL Qap QaX Qbp Qbu Qab.
Import Qjc SiteTracker.
Import Basic.
Import Qem QeN Qd9.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QfW Qee.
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
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QN QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qjq Qdx Qcg Qff Qoq.
Open Scope N_scope.
Import ListNotations.
Import QrL Qsp QFv QGP QeW.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qff QsT QKA QFL Qdxb.
Import QbY.
Import Qevf.
  Definition Ymtj:=Eval vm_compute in N.max Qevf.paired_fee(N.max(N.max((QenF.YmiG+4997)/4998) (N.max((small_round*3+1)/2) ((QelT.Ymbg+4)/5))) (N.max((N.max read_fee(N.max small_round QenF.YmiH+frame_deposit)+97)/98) (N.max((Qevg.whole_price+97)/98) ((Qel4.whole_price+frame_deposit+10997)/10998)))).
Definition Ymtk:=Eval vm_compute in YlmK QeaU.Ylpo YFk(Ymtj*(YFk+98)+last_round).
Theorem system_frames:Qdlz.first_heads_code ->YkR Yfd ->Yyx lean_rate(Yh guestFn_run_frames)Ymtk.
Proof.
intros First G;change Ymtk with(YlmK QeaU.Ylpo YFk(Ymtj*(YFk+98)+last_round)).
refine(Qevh.system_frames QelT.Ymbg lean_rate small_round Ymtj frame_deposit last_round QeaU.Ylpo QenV.pair_bound read_fee QenF.YmiG QenF.YmiH Qevg.whole_price Qel4.whole_price QelF.YmbC _ _ _ _ _ _ _ _ _ _ _(QenV.lower_split_given First YwR G) (read_hold First G) (QenX.poor_split_rounds YwR G) (Qegn.poor_split_rounds YwR G) (Qego.YlzM YwR G) (Qegy.Ylzw YwR G) (QelF.YmbD YwR G)_(QelT.selfish G) (QelT.hashed G) (expanded G) (QeaU.Ylps YwR G) (Qevg.whole_given YwR G) (Qevg.Ymth YwR G));vm_compute;try discriminate.
Qed.
Theorem Ymtl:Qdlz.first_heads_code ->YjL YFC YE1 ->YK2 ->Yyx lean_rate(Yh guestFn_run_frames)Ymtk.
Proof. intros First A C;exact(system_frames First(YkhR(Ykgz YR _ _ A)C)). Qed.
End Qevi.
Module Qevj.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN Qrl QnR QdJr QdJs QdJY QdJq.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdWT.
Definition cap_key:=strlit "dep_cap".
Definition potential(v:panSem.v 64):N:=match v with Val(Word c)=>Yl9D c|_=>0 end.
Definition log_base:N:=Y5a+3700.
Definition log_next(c:panSem.v 64)(l:env)(_:world)(j:N):Prop:=exists d,assoc cap_key l=Some d/\ j+YWU*potential d<=log_base+YWU*potential c.
Local Opaque YWU Y5a.
Lemma log_go(c len:panSem.v 64)w:goes log_specs 60 log_row[(cap_key,c);(strlit "dep_n",len)]w 0(fun _=>True) (fun _ _ _=>True) (log_next c) (fun _ _ _=>True).
Proof.
unfold log_row,log_loop,YZe,YUM,YkYZ,guestFn_process_general_purpose_requests,log_specs,cap_key;cbn[Yh body].
mwalk;rewrite ?same_known,?YkYd in*;try exact I.
all:try(unfold log_next,cap_key;eexists;split;[reflexivity|]).
all:try(unfold after,log_base in*;lia).
all:lazymatch goal with H:Yl9F[_;_;Val(Word ?n)]_,G:(if word_cmp Lower ?c _ then _ else _)<>_|- _=>cbn[Yl9F]in H;pose proof(Yl9E c n H G)as Step;pose proof(N.mul_le_mono_l(N.succ(Yl9D(c*n2w 2+n2w 1024)%w)) (Yl9D c)YWU ltac:(lia))as Less;rewrite N.mul_succ_r in Less;cbn[potential];unfold after,log_base in*;lia end.
Qed.
Definition slot {F} (s:state 64 F)x:=match FLOOKUP(locals s)x with Some v=>v|None=>ValWord(n2w 0)end.
Definition has_cap {F} (s:state 64 F)c:=forall u,FLOOKUP(locals s)cap_key=Some u ->u=c.
Lemma slot_cap {F}(s:state 64 F):has_cap s(slot s cap_key).
Proof. intros u H;unfold slot;now rewrite H. Qed.
Lemma log_row_next {F}(s t:state 64 F)c j:mapped s ->has_cap s c ->evaluate(log_row,s)=(None,t) ->source_work YA log_row s=Some j ->exists d,has_cap t d/\ j+YWU*potential d<=log_base+YWU*potential c.
Proof.
intros M A E W.
set(w:={|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|}).
assert(V:YND s w)by(split;[reflexivity|intros;reflexivity]).
assert(L:env_is s[(cap_key,c);(strlit "dep_n",slot s(strlit "dep_n"))]).
{ intros x v u D U;cbn[assoc]in D;destruct(Yc8 x cap_key)as[->|].
- injection D as<-;exact(A u U).
- destruct(Yc8 x(strlit "dep_n"))as[->|];[injection D as<-;unfold slot;now rewrite U|discriminate]. }
pose proof(@goes_sound F log_specs 60(log_specs_ok F)log_row s _ w 0 _ _ _ _ M L V(log_go c _ w)_ _ _ E ltac:(discriminate)W)as Cost.
destruct Cost as(l&u&Env&_&d&D&Pay). exists d;split;[intros z Z;exact(Env _ _ _ D Z)|exact Pay].
Qed.
End Qevj.
Module Qevk.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj QhC.
Import QJP Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qfj Qds QrN Qrl QnR QdJs QdJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qevj QdWY QdWb.
Definition value_at {F}(s:state 64 F):=match FLOOKUP(locals s)cap_key with Some v=>v|None=>ValWord(n2w 137438953472)end.
Definition balance {F}(s:state 64 F):=YWU*potential(value_at s).
Lemma found {F} (s:state 64 F):has_cap s(value_at s).
Proof. intros x H;unfold value_at;now rewrite H. Qed.
Lemma credit_le {F} (s:state 64 F)c:has_cap s c->balance s<=YWU*potential c.
Proof.
intros A;unfold balance,value_at;apply N.mul_le_mono_l.
destruct(FLOOKUP _ _)as[x|]eqn:H;[rewrite(A _ H);lia|apply N.le_0_l].
Qed.
Definition left {F}(r:option(panSem.result 64))(s:state 64 F):=match r with None=>balance s|_=>0 end.
Definition carries {F}(p:prog 64)(n:N):=forall(s:state 64 F)r t h,mapped s->evaluate(p,s)=(r,t)->r<>Some TimeOut->source_work YA p s=Some h->h+left r t<=n+balance s.
Lemma capacity_window {F} guard base key scale stride byte:Ya9d log_row=Some(byte,indexed_address base key scale) ->nested_stride base log_row=Some 0 ->nested_stride key log_row=Some stride ->0<stride*scale<=32 ->let cost:=YA(While guard log_row)in @carries F(While guard log_row) (cost+YkYe+(cost+log_base)*Yko(stride*scale)).
Proof.
intros read base_fixed step range cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+Y5u base key scale stride st).
set(fuel:=fun st c=>(cost+log_base)*rank st+YWU*potential c).
assert(bound:h+left r t<=cost+YkYe+fuel s(value_at s)).
{ eapply(Yl9V YA guard log_row(fun st k=>mapped st/\exists c,has_cap st c/\ k=fuel st c)YkYe balance); [intros st z[_[c[A ->]]];unfold fuel;pose proof(credit_le _ _ A);lia| |split;[exact M|exists(value_at s);split;[apply found|reflexivity]]|exact E|exact good|exact W].
intros st k v res u[Map[c[A0 ->]]]G nz clk B nt j J.
pose proof(YkYf F(dec_clock st)res u j Map B nt J)as Last.
destruct res as[res|];[destruct res|];try solve[lia|exact(QdWb.no_brk log_row eq_refl _ _ B)].
all:destruct(Ya9e _ _ _ _ _ _ read B ltac:(auto))as[val V];destruct(Ya7I _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);destruct(Ya7G _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhI _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhI _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhI _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
destruct(log_row_next(dec_clock st)u c j Map A0 B J)as(d&Cap&Pay).
assert(L:rank u<rank st).
{ unfold rank,Y5u;rewrite(Yvy _ _ _ _ _ scale p' i'),Ya9f.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya26;assumption. }
assert(Pos:0<cost)by(change(0<1+operand_steps guard);lia).
assert(L0:(cost+log_base)*(rank u+1)<=(cost+log_base)*rank st)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in L0.
exists(fuel u d);split;[unfold fuel;lia|split;[split;[exact(YI _ _ _ _ B Map)|exists d;auto]|unfold fuel;fold cost;lia]].
}
unfold balance;unfold fuel in bound;assert(S:rank s<=Yko(stride*scale)).
{ unfold rank,Y5u.
unfold Yko;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
}
nia.
Qed.
End Qevk.
Module Qevl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj.
Import Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qfj Qds QrN Qrl QnR QdJs QdJY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qevj Qevk.
Local Open Scope fmap_scope.
Lemma paid_dec {F} key sh e q n:key<>cap_key -> @carries F q n -> @carries F(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Ne Q s r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;cbn[left];lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;cbn[left];lia].
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s)_ _ _ M B Nt J)as P.
unfold left,balance,value_at in*;cbn[set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE in P. destruct(decide _)in P;[congruence|].
destruct(FLOOKUP(locals s)key);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;lia.
Qed.
Lemma paid_inc {F} x e:x<>cap_key ->@carries F(Assign Local x e)(YA(Assign Local x e)).
Proof.
intros N s r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;cbn[left];try lia.
unfold balance,value_at;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|lia].
Qed.
Lemma seq_fee {F} p q a b:@carries F p a->@carries F q b->@carries F(Seq p q)(1+(a+b)).
Proof.
intros P Q s r t k M E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(P _ _ _ _ M L Nt J);injection W as<-;change(1+j+left(Some z)u<=1+(a+b)+balance s);cbn[left]in*;lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
pose proof(P _ _ _ _ M L ltac:(discriminate)J)as X;cbn[left]in X.
pose proof(Q _ _ _ _(YI _ _ _ _ L M)E Nt Hw).
injection W as<-;change(1+(j+h)+left r t<=1+(a+b)+balance s);lia.
Qed.
Definition log_extra:N:=Eval vm_compute in YkYe+(4+log_base)*Yko 8.
Theorem log_loop_work F:@carries F log_loop(4+log_extra).
Proof.
rewrite(proj2 loop_shapes);exact(@capacity_window F log_guard(strlit "lp") (strlit "j")8 1 false eq_refl eq_refl eq_refl ltac:(split;reflexivity||discriminate)).
Qed.
Theorem row_fee F:@carries F YZe(100+log_extra).
Proof.
assert(P:exists x,@carries F YZe x/\ x<=100+log_extra).
{ eexists;split. - do 4(eapply paid_dec;[discriminate|]). eapply seq_fee;[apply log_loop_work|apply paid_inc;discriminate]. - vm_compute;discriminate. } destruct P as(x&P&L);intros s r t k M E G W;specialize(P s r t k M E G W);lia.
Qed.
End Qevl.
Module Qevm.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qao.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN Qrl QnR QdJs QdJY QdKU.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qevj QdWT Qevk Qevl QdWR.
Definition receipt_extra:N:=Eval vm_compute in(100+log_extra)+(4+(100+log_extra))*31457280+YWU*37.
Theorem limited_receipt {F}(s t:state 64 F)n i r h:n<=31457280 ->Yl9A n s i ->mapped s ->evaluate(YUM,s)=(r,t) ->r<>Some TimeOut ->source_work YA YUM s=Some h ->h<=4+receipt_extra.
Proof.
intros Small Cur M E good W.
set(cost:=YA(While YkYa YZe)).
set(fuel:=fun(st:state 64 F)j=>(cost+(100+log_extra))*(n-j)+balance st).
assert(bound:h<=cost+(100+log_extra)+fuel s i).
{ refine(Ykbu YA YkYa YZe(fun st k=>mapped st/\ exists j,Yl9A n st j/\ k=fuel st j) (100+log_extra)_(fuel s i)s r t(conj M(ex_intro _ i(conj Cur eq_refl)))E good h W).
intros st k v res u(Map&x&Ix& ->)G nz clk B nt j J.
pose proof(row_fee F(dec_clock st)res u j Map B nt J)as Last. change(balance(dec_clock st))with(balance st)in Last.
destruct res as[res|];[destruct res|];cbn[left]in Last;try solve[unfold fuel;rewrite N.add_0_r in Last;eapply N.le_trans;[exact Last|rewrite N.add_comm;apply N.add_le_mono_r,N.le_add_l]].
- pose proof(YhI(strlit "i")YZe 1 eq_refl(dec_clock st)_(proj1(proj2 Ix)))as Delta;rewrite B in Delta;contradiction.
- pose proof(Yl9B st u n x v _ Small Ix G nz B ltac:(auto))as Next;pose proof(proj1 Next)as Lt;assert(Pos:0<cost)by(change(0<4);lia);assert(L0:(cost+(100+log_extra))*(n-(x+1)+1)=(cost+(100+log_extra))*(n-x))by(f_equal;lia);rewrite N.mul_add_distr_l,N.mul_1_r in L0;exists(fuel u(x+1));unfold fuel;fold cost;rewrite<-L0;split;[lia|split;[exact(conj(YI _ _ _ _ B Map)(ex_intro _(x+1)(conj Next eq_refl)))|lia]].
}
assert(C:potential(value_at s)<=37)by(unfold potential,Yl9D;destruct(value_at s)as[[m]| |];lia).
unfold fuel,balance in bound;change cost with 4 in bound.
change receipt_extra with((100+log_extra)+(4+(100+log_extra))*31457280+YWU*37);nia.
Qed.
Print receipt_extra.
End Qevm.
Module Qevn.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab QeN Qso Qwq QsZ QPV.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Q7t Qe4.
Import string.
Import Quq QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qcg Qff QdJ6 QrN QnR QdJs.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdJu Qevm Qzw Qwh.
Definition layer0:=(strlit "record_pre_state_read",price_of refreshed guestFn_record_pre_state_read)::refreshed.
Definition layer1:=(strlit "get_pre_state_account_optional",price_of layer0 guestFn_get_pre_state_account_optional)::layer0.
Definition layer2:=(strlit "get_account_optional",price_of layer1 guestFn_get_account_optional)::layer1.
Definition layer3:=(strlit "get_account",price_of layer2 guestFn_get_account)::layer2.
Definition nodes:=(strlit "nodedb_lookup",price_of layer3 guestFn_nodedb_lookup)::layer3.
Definition code_db:=(strlit "ws_get_code",price_of nodes guestFn_ws_get_code)::nodes.
Definition keyed:=(strlit "sk_make",price_of code_db guestFn_sk_make)::code_db.
Definition layer4:=(strlit "get_code",price_of keyed guestFn_get_code)::keyed.
Definition layer5:=(strlit "ext_code_of",price_of layer4 guestFn_ext_code_of)::layer4.
Definition layers:=Eval vm_compute in List.firstn 9 layer5.
Definition recent:=layers++refreshed.
Lemma Ymtm:YYE recent.
Proof. apply Ykam;[exact account_prices_ok|vm_compute;reflexivity]. Qed.
Definition Ymtn s:=rate_quote(Ym4(over recent)2) (over recent) (Ybh[(strlit "process_unchecked_system_transaction",s);(strlit "alloc",84)])100%nat(Yh guestFn_process_checked_system_transaction).
Eval vm_compute in List.map snd layers.
Eval vm_compute in Ymtn 0.
Local Opaque Qevm.receipt_extra Ym4 YSV.
Section Price.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis env:Yhi root start(over recent).
Theorem checked_paid s c:Ybt C root start(Yh guestFn_process_unchecked_system_transaction)s ->Ymtn s=Some c ->Ybt C root start(Yh guestFn_process_checked_system_transaction)c.
Proof.
intros S Q.
pose proof(YkYr C root start _ _ _ _ _ _ YkPg(YkYr C root start _ _ _ _ _ _ QBr.alloc_decl(no_rate C root start) (alloc_paid C root start))S)as R.
exact(YkUv C _ _ _ root start(fun p n H=>YWd _ _ _ 2 env p n H)env R _ _ _ Q).
Qed.
End Price.
End Qevn.
Module Qevo.
Import Qbg Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QXC QRu QX5 QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QU Qcb QlG QQ Qc4 QJ QN QjP QED Qat QiN QZ Qaa Qas QG Qa9 Qai QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq QYJ.
Import QUL Q3l.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQr SiteTracker QsI Qe0 QbPN.
Import Qdte QdSa Qdm1 Qdtd QbT Qu6 Qao QdXM.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+ ((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+ ((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->YbZ wb s(Yh guestFn_create_ether)wd_credit_price ->YbZ wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->Ybq s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply Yxw.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg0n start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y10 _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yxw _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End Qevo.
Module Qevp.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ QY Qaw Qcy Qb6 Qfk Qem QbL Qgc QeN Qcl Qcn Qfl Qv6 QrC Quc QMv QWd.
Open Scope N_scope.
Import QcJ QbL.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qcb SiteTracker.
Import Qevo.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Import Qdtm QdSW Qdtn QdSV Qdtd Qevo.
Theorem withdrawal_phase:phase_ok Withdrawals Qevo.withdrawal_cost.
Proof.
change(YjL wb withdrawal_cost).
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5 Ycn)(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))) (Yab _ _(Yab _ _(Yl1A Ycn Yei)(Yl1B Ycn Yei)) (Yab _ _(withdrawal_create_price Ycn Yei)(withdrawal_merge_price Ycn Yei))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)sys r t j Root Ms.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(Ykz7 input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yef in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:YbZ wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkMe(set_clock k s0)x 0 M0 B U0 P0(reached_trans _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(Yx6(Ycw 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior) (Price sys Root)Budget r t j).
Qed.
End Facts.
Eval vm_compute in Qevo.withdrawal_cost.
End Qevp.
Module Qevq.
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
Import QU QT QbT QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qgc Qu6 QbT Qj2 QJ QeQ Qg2 QaP Qm0 QdZg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdf9.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost r1 r3 r4 w e L c:=YTW(count_word "sw") (YTW zero(1+((scan_cost(below(strlit "i") (var "cap"))storage_row r1 L+c*(251658241+depth))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Wit:YbZ root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=251658241+depth.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start storage_row r1 ->YbZ root start YEU r3 ->YbZ root start account_row r4 ->YbZ root start YSI e ->YbZ root start YG5(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(Ybq s YG5(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab&pos&Tab&Slot&Fit).
destruct phrases as(E1&E2&E3&E4&E5&E6&E7&E8&_).
destruct root_strides as(St&Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(YSF root start);[exact R|];intros v V R1.
pose proof(YLq _ _ _ _ _ Tab Slot V)as ->.
apply(YSF root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as<-.
set(s2:=set_var(strlit "i")_ _)in*.
assert(Cap:Ya s2(strlit "cap")pos)by(apply YRj;[discriminate|apply YDK]).
rewrite E2 in R2|-*.
apply Yxw.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")storage_row pos r1 L _ small _ _ _ Row1 _ M(YDK _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(Y4K "cap" storage_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact Initial. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YI _ _ _ _ Run M)as M3.
pose proof(YkLH(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YkLI;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs&_&Look&_).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply YRj;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply Yc3B;intros z Z Run4;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YEU YkLN pos r3 _ L); [exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small|intros st y;exact(Y4K "cap" YEU pos st y(f_equal(fun x=>snd(fst(fst x)))St)) |intros st H;exact H|exact Row3|exact R5|exact M4|apply YDK|apply YRj;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab&apos&Atab&Aslot&Afit).
rewrite E6 in R6|-*;apply(YSF root start);[exact R6|];intros av AV R7.
pose proof(YLq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply Yc3B;intros z Z Run7;cbn[zero eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YSI apos r4 e L); [exact(f_equal(fun x=>snd(fst x))St)|exact small|intros st y;exact(Y4K "acap" account_row apos st y(f_equal snd St)) |intros st H;exact H|exact Row4|exact R8|exact M6|apply YDK|apply YRj;[discriminate|apply YDK]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End Qevq.
Module Qevr.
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
Import QT QQ QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm Qj2 QJ QeQ Qg2 QaP QkT Qm0 QdZg Qdf9 Qcg QxY QzP QyO QAf QdfA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QdfB Qevq.
Definition low_root_calc L c za callee w:=bind(heap_quote c callee no_marks(paying za)copy_slot) (fun d=>bind(heap_quote c callee(mslot(slot_fee c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YkLR) (fun t=>bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>bind(heap_quote c callee(at_mpt(fee b)) (paying za)storage_row) (fun r1=>bind(region_quote no_marks no_loops callee YEU) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YSI) (fun e=>region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YUS root start L.
Hypothesis Env:Yhi root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:YbZ root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=root_body_pays root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s ->mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YG5 s ->room s<=251658241+depth.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->YbZ root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>YP2 root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d&Qd&Q);apply bind_some in Q as(r&Q0&Q);apply bind_some in Q as(t&Qt&Q);apply bind_some in Q as(b&Qb&Q);apply bind_some in Q as(r1&Q1&Q).
apply bind_some in Q as(r3&Q3&Q);apply bind_some in Q as(r4&Q4&Q);apply bind_some in Q as(e&Qe&Q).
assert(Copy:paid C root start copy_slot d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite slot_marks in In;destruct In as[[= <- <-]|[]];exact(slot_paid root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YY9(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start storage_row r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(YP2 root start _ _ replay n Env _ Q);apply YS4;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End Qevr.
Module Qevs.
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
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcn Qfl QcR Qj2 Qyl QaP QbM QY.
Import Qys QsE QpK QJ QY QyO QxY QvJ Qzt QcR Qwh Qzw QdXb Qcg Qdf7 Qdf8 Qdf9 QdfB QdfC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaw Qcy Qb6 QcR QdfD Qevr.
Definition Ymto:N:=Eval vm_compute in match low_root_calc table_limit rate root_paid(over cached)YYw with Some n=>n|None=>0 end.
Lemma Ymtp:low_root_calc table_limit rate root_paid(over cached)YYw=Some Ymto/\dead_cost replay<=Ymto.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Eval vm_compute in Ymto.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over YYw Ymto cached.
Theorem Ymtq:phase_ok StateRoot Ymto.
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn) (Yab _ _ YkMB(Yab _ _ cached_prices_ok(Yab _ _ YkOE(Yab _ _(funded_mpt _ rate_covers)root_heap_paid)))))).
intros input ctxt s0 k((D&Facts) &Counts&Env&Bw&Fund&Rootp)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)(proj2 Ymtp)).
- refine(funded_root_paid replay en table_limit rate YYw root_paid(over cached)_(Counts en At _)_ _ _ _ _ _ _ _(proj1 Ymtp)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+vm_compute;reflexivity.
+vm_compute;reflexivity.
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As;exact(Rootp s1(reached_trans _ _ _ _ _ _ At As)).
+intros s1 As M1;exact(shifted _ _ _ _(Fund s1(reached_trans _ _ _ _ _ _ At As)M1)).
+intros s1 As;apply cap_space.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M0&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites))as(Un&P).
exact(cap_arenas _ s1 0 M0 B Un P(N.le_0_l _) (reached_trans _ _ _ _ _ _ At As)).
Qed.
End Qevs.
Module Qevt.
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
Import Parameters.
Import QN QT Qbe Qf0 QaZ QaQ QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QQ Qab QgM Qjy QJ QaQ QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ Qav QaX.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Import QcJc QdV8 QdJV QdVA QdVH QdVJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO Qat QCf QAW QQ.
Import QcJM QcJI QwW.
Import QZ7.
Import QcJQ QcJR.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa Qav QT.
Import Qbs QcJb QdV6 QdV7 QdV3 QdV0 QdV1 QdIi.
Definition sound_account {F}(en:state 64 F):=(returned_at(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\ quick_members(Yh guestFn_bal_encode_account)en/\ quick_gets(Yh guestFn_bal_encode_account)en).
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs&Args&Look&_)u Reach;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yhux s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yhtu s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }
destruct(Ya3 _ _ _ _ Reach)as[(_&Eq)|(q&y&C&Tail)].
- subst u;split;[intros x z v At Run;exact(Yl5C X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run)|split;intros x z v kq At Run Wq;[exact(Yl5N X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)|refine(N.le_trans _ _ _(Yl5T X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)_);vm_compute;discriminate]].
- let k:=eval hnf in(Yh guestFn_bal_encode_account)in change(Yh guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaR account_mark Yl5E Yh9Z a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop) (parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAR).
Hypothesis Rd:Yqa X s1 hp acc rows R out Q.
Hypothesis Wc:YA3 X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(YhuN s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yhuc s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgM:=eapply(YhvI s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yhut].
Local Ltac u256_at:=eapply(YhvK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yhvn s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yhvg;discriminate|eapply(Yhvp s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YHS:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YhvZ;known).
Local Ltac add_step:=add_width.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(Yl56 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(Yl53 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl);inside.
Local Ltac vsq T:=eapply(Yl54 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply YhvP;first[apply Yhuu|known]).
vb ltac:(vi)ltac:(eapply YhvW;known).
vsq ltac:(eapply t_call;eapply Yhvb;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(Yl57 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yl58 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YhvD;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yhv8).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv); [refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside] |refine(Yhua s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
YHS. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YHS. }
{ inside. }
YHS. }
{ inside. }
vb ltac:(vi)ltac:(eapply YhvP;first[apply Yhvh|known]).
eapply(Yl55 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yl5D s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YhvD;known).
bind_with ltac:(eapply(Yhw2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. YHS. }
{ inside. }
vb ltac:(vi)ltac:(eapply YhvD;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(Yhw2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)sound_account account_mark Y6Q eq_refl YQl);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yhtv X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
End Qevt.
Module Qevu.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdVm QdIk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Local Opaque Ys2 YST.
  Import QdVn.
Theorem Ymtr n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=Yct+31 ->w2n q0=w2n p+9 ->a<=h -> (forall k,k<=h+slot_rate*(Yct+200-w2n p)+1400000000000000 ->kx k) -> (forall i q w1 w' k,w2n p+9<=w2n q<=Yct+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Ye2(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=Yct+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold Yct in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+1400000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,Yct in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+repeat first[match goal with|- get_spec _ _ _ _=>unfold get_spec;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in*.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(sorted_items _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _/\_|- _=>destruct S as(Sa&Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
*sums;unfold Yct in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=Yct+41)by(sums;unfold Yct in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qevu.
Module Qevv.
Import Qevu.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QdJV QdVm QdVn QdVo QdVp QdIk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Local Abbreviation spec_ok F:=(@Qds.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<Yct ->w2n(d+n2w 9)%w+1<=w2n p<=Yct+9 ->a<=40000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) -> (forall k,k<=account_base+account_rate*(Yct+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,compact_account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop): (forall k,k<=account_base+account_rate*(Yct+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,compact_account_out d v k ->kr v w' k) ->goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YOm _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<Yct/\w2n st9+1<=w2n p<=Yct+31)by(plain;split;[assumption|rewrite cursor_add by(unfold Yct in*;lia);lia]);assert(Ha:a<=14000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(Ymtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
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
End Qevv.
Module Qevw.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN Qrl QjE QcJe QcJf QcJh QnR QcJk QcJl QcJn QcJo QcJp QcJq QcJv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Import QcJw QdJV Qevv QdVq QdIj QdVs.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdIj.body_ok list_tail s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(proj1(Cap u R)) (proj1(proj2(Cap u R))) (proj2(proj2(Cap u R))))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End Qevw.
Module Qevx.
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
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds Qg3.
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
Import QN QT QU Qaa Qbe Qf0 QZ Qag QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import Qkk QG.
Import QN QT QU QZ Qaa QQ Qab QgM Qjy QJ QaQ Qau QZ7.
Import SourceSemantics.
Import extra.
Import Qjy.
Import Qao Qay QiF Qa7 Qap QgI QdH QbT Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import Base.
Import QmZ QaX.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qac ProtectedGlobal.
Import QbX.
Import QaM QaH QfF Qqb QtK QeN.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdO QG Qat QCf QAW QQ.
Import QcJM QcJI QeS QwW QcJN.
Import QZ7 Qau.
Import QcJQ.
Import QcJU Qab.
Import QcJW Q4b Qjy.
Import QcJX.
Import QcJY QcJZ.
Import QcJa QT.
Import QcJb QcJN QcJc QH7 Qag QJ.
Import QrN Qrl QcJe QcJf QcJh QnR QcJk QcJl QcJn QcJo QcJp QcJw QKR Qn0 Qao Qay QbM.
Local Opaque source_work.
Local Abbreviation Ybq:=(QbT.Ybq).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdO Q0F QdId QdIe QdIf.
Local Definition sourceBase:N:=2701131776.
Import QdIg QdIi QdIj QdJV QdVq.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached list_tail s(Yh guestFn_bal_encode_account)en ->returned_at(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows/\ quick_members(Yh guestFn_bal_encode_account)en/\ quick_gets(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcW s hp tab segs recs zones ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit.
Proof.
intros M(_&Name&_&_&Index&_);split;[exact Name|].
destruct Index as[(ks&ns&ord&half&Lay&_)|((ks&ns&ord&half&pos&nx&_&Ready&Range&Twice&_) &_)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay&_) &_);exists pos;split;[apply Lay|].
pose proof(YauF _ _ _ _ _ _ _ _ _ M Lay)as(L&_).
change(2*half<=3932157)in L;unfold pair_limit;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit.
Proof. intros(M&_& (h&rows&Q&parts&records&zones&_&_& (Dir&_)) &_);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdIh.spec_ok list_tail s(strlit "bal_encode_account")QdVq.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdIh.specs_ok list_tail s count_table.
Proof. intros A;refine(QdIh.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdIh.YkMS _ _ _(QdIf.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YTE s tab pair_limit) ->Ybq s list_tail few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le).
destruct(Yhso F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdIj.goes_work list_tail s count_table 150 list_tail s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgM;rewrite<-Wm;unfold Yl in Slot;rewrite Slot;exact Le.
Qed.
Import QdVS.
Definition few_scanned_cap:N:=scan_cost 1966078+scan_cost 0+few_tail_cap+28.
Lemma limit_cast(s:state 64 F)p a b:Ybq s p a ->a<=b ->Ybq s p b.
Proof. intros B C r t k E Nt W;exact(N.le_trans _ _ _(B r t k E Nt W)C). Qed.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24: (forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->Yqa X en hp acc rows R out Q ->YA3 X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yl en bs 8=Word(Yo r8) ->Yl en bs 24=Word(Yo r24) ->YaB en hp r8 ->YaB en hp r24 ->Yaw r8=20 ->Yaw r24=52 -> (forall b n,YV r8 b n ->X b n/\Y b n) ->(forall b n,YV r24 b n ->X b n/\Y b n) ->Yl en(Yo r8)24=Word c8 ->w2n c8<=scan_limit ->Yl en(Yo r24)24=Word c24 ->w2n c24<=scan_limit ->w2n c8+w2n c24<=1966078 ->Ybq en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24 Joint.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QcJx.YhyD in*;unfold QcJx.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply limit_cast.
apply YQx;intros sr E1.
pose proof(QcJx.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yo r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QcJx.one_shape _ _ _ E1)))as At1.
apply YQx;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QcJx.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yl en(Yo r24)24)=ValWord c24);refine(Yhup _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply YQx;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YOC X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yo r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Yr1;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YhwA X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QcJx.YhyC in*;apply YQx;intros ar E5.
pose proof(QcJx.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yl s4 bs 8=Yl en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yo r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QcJx.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yl s4(Yo r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yo r8)88)by(unfold YV,YIi,Yr5;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YD.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YOC X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yo r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yl s5(Yo r8)24=Word c8)by exact Head.
clearbody s5;apply Yr1;[apply YkMJ|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Yr1;[apply YkMJ|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YF2 _ _ _ _ A6)as(c6&E6& ->);destruct(YF2 _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yhup _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YOC X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yo r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Yr1;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YhwB X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkMI;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
clear -Joint.
unfold few_scanned_cap,scan_cost.
revert Joint;generalize(w2n c8) (w2n c24).
intros a b J.
change(10+scan_rate*(1966078+1)+(10+scan_rate*(0+1))+few_tail_cap+28)with(scan_cost 1966078+scan_cost 0+few_tail_cap+28).
apply N.le_trans with(scan_cost b+scan_cost a+few_tail_cap+28).
- unfold scan_cost;generalize(10+scan_rate*(b+1)) (10+scan_rate*(a+1))few_tail_cap;intros.
repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end.
repeat match goal with|-context[operand_steps ?p]=>let n:=eval vm_compute in(operand_steps p)in change(operand_steps p)with n end.
lia.
- unfold scan_cost;pose proof(N.mul_le_mono_l _ _ scan_rate J);unfold scan_rate in*;lia.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End Qevx.
Module Qevy.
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
Import QbT QaP QeQ QT QN QQ Qds Qcn Qfl QcR Qej Qyl Qys QdId Qay QJ QbM QaT Qat QaE QcJI QcJM QdF0 QcJw QdIe Qcb QcJJ QdER QcC QNJ Qae Qaw Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation Ybq:=(QbT.Ybq).
Import QdIg.
  Import Qevt Qevw QdVu Qevx.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->Ybq s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(YQx _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->Yk7O caller bs low arr ->Ybq(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkMG caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&Apart) &Unique&_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yn in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaL]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaL]))by(right;right;left;reflexivity).
inversion All as[|a r8 al rest A8 Ar];subst.
inversion Ar as[|a r16 al rest2 A16 Ar2];subst.
inversion Ar2 as[|a r24 al rest3 A24 Ar3];subst.
assert(Diff:Qat.Yo r8<>Qat.Yo r24).
{ inversion Unique as[|x xs N U];intro Eq;apply N;right;left;exact(eq_sym Eq). }
assert(M8:List.In r8(r8::r16::r24::rest3))by(left;reflexivity).
assert(M24:List.In r24(r8::r16::r24::rest3))by(right;right;left;reflexivity).
pose proof(proj1(Fresh _ M8))as I8;pose proof(proj1(Fresh _ M24))as I24.
pose proof(YaQ caller hq r8 I8)as Re8.
pose proof(YaQ caller hq r24 I24)as Re24.
pose proof(Seg _ _ In8 A8 Re8)as X8;pose proof(Seg _ _ In24 A24 Re24)as X24.
destruct A8 as(S8&B8&R8);destruct A24 as(S24&B24&R24).
destruct(pair_entries caller caller hq hq r8 r24 Re8 Re24 R8 R24(Apart _ _ M8 M24 Diff))as(u&v&Cu&_&Cv&_&J).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qat.Yo r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qat.Yo r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_ _).
- exact(YLV X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yht1 X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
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
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkMA Yei)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite YaO in Work;exact(N.le_trans _ _ _(YkM9 _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkMH start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdGC.YkBt input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YP):word 64).
assert(Lw:w2n low=w2n lg+YP)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yaa _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End Qevy.
Module Qevz.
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
Import QaP QeQ Qay QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdQe QdTq.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZw.
Import QdZx.
Import QdZy Qda1 Qda2.
Import Qda3 Qda7 QnR.
Import QdJl QeC Qdu7 QduS.
Local Transparent Yi guestAst.
Lemma vector_decl:Yky(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ye4 100);(strlit "heap_release",Ye4 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlDd);(strlit "memzero",YlDd)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YhxL F).
- exact(YhxM F).
- exact(YlhS F).
- exact(small_good F).
- exact(YlDe F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkQI F)).
- exact(YlDe F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkQJ F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(315910500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YkX4 F(strlit "htr_bytes_vector") [top;(0,96);top]315910500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YkX9 in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlDd;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in*;lia|apply R;[unfold small_price,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qa8 Qbx Qdu5 Qhc Qdu8.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydq F(YaI fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaI fast_leaves)YlhM.
End Qevz.
Module Qew0.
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
Import QeQ QU QT QN QQ QaN QdH QdKY QdKZ QJ QaM QdPh.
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
Import QU QT Qa8 QbT Qao QQ QN Qbx Qbn QbM Qay.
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
Import Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qpk Qdu5 Qdu6 QduO QduD QduF QduG Qevz.
Definition single_fee:N:=2700000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YWf.
Definition selected_price f:=Yda(YaI fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YZk=Some f -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YGD w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YA rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(Yda _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(Yaz YA(selected_call f)s)as(j&J).
destruct(YlhY YWf w f YZk s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkuA YWf w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(YdY _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YZk=Some f ->List.In(f,1%nat)YVQ -> (match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YGD w->QbT.Ybq s request_loop(YlhN rg rb single_fee).
Proof.
intros P In Bound;refine(YlhO rg rb single_fee(fun u:state 64 F=>Ya u YGD w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkuA YWf w f _ a Ka P)in E.
refine(Ykca YVQ f YWf i_key(Var Local Yktz)32 1(fun u=>Ya u YGD w)YkcT In(proj2 QdPh.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybg YGD(counted_call f YWf i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykcb _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=YlhN rg rb single_fee.
Lemma request_loop_work {F}:@Yb1 F YA request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w&Not).
assert(K:Ya s YGD w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YZk in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykts _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Yktt _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Yktu _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Yktv _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Yktw _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaI leaves)YkuB with Some n=>n|None=>0 end.
Lemma list_work {F}:@Yb1 F YA YkuB list_fee.
Proof.
refine(YCj(fun _ _=>Some dispatch_loop_cost)_ Yd4C _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves|+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match Yda(YaI request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Yb1 F YA requests total_requests.
Proof. refine(YdY _(YlX _ _ _ _ _ _ Yd4C YkuH list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End Qew0.
Module Qew1.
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
Import QeQ QT QN QQ QdH QdKY QJ QaM QdPh.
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
Import QT Qa8 QQ QN Qbx QbM.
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
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN QQ Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QduI QduB QduM Qdtz Qdu5 Qevz Qew0 Qfl Qaw Qah.
  Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some tx_fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaI fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):Yhi root start(YaI fast_leaves).
Proof. intros f ps p sh n D Q;apply Ydr;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Lemma tx_loop_reached:YbZ QG.entry_call start YliB tx_fee.
Proof. intros s r t k R M;exact(YliD F s M(Ylh3 start s Ms Base R)r t k). Qed.
Lemma payload_reached:YbZ QG.entry_call start payload thin_payload_fee.
Proof.
refine(YUL _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=tx_fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Ydr;change(leaf_loop_fee(Yku3 YliC) (loop_part YliC)=Some price)in P.
exact(root_loop(Yku3(site Yku2 payload))_(Yku4(site Yku2 payload))_ price Yktr(proj2(proj2(proj2 Yku5)))P).
Qed.
Definition thin_prices:=outer_prices total_requests|+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:Yhi QG.entry_call start(YaI thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaI,thin_prices,outer_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkuQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydr,requests_work. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N3];[congruence|].
apply Ydr;exact(Yd4C _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match Yda(YaI thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:phase_ok Merkle thin_merkle.
Proof.
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as B.
refine(YMu _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
Print thin_payload_fee. Print thin_merkle.
End Qew1.
Module Qew2.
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
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4J Qdn7.
Import Qdn8.
Lemma Ymts:code_rel2 YalJ(alist_to_fmap YlXP) (fromAList YlXQ).
Proof.
assert(F:make_funcs FrontendCrep.crep=make_funcs YlXP).
{ unfold make_funcs,YlXP;generalize FrontendCrep.crep;intro l.
rewrite !LENGTH_length,length_map.
set(ch:=fun x:funname*(list N*crepLang.prog 64)=>let '(f,(ns,p)):=x in(f,(ns,cticks(entry_fee f)p))).
assert(N:MAP FST(List.map ch l)=MAP FST l)by(subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn[MAP List.map FST];f_equal;assumption]).
assert(L:MAP(fun x=>LENGTH(FST(SND x))) (List.map ch l)=MAP(fun x=>LENGTH(FST(SND x)))l)by(clear N;subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn[MAP List.map FST SND];f_equal;assumption]).
rewrite N,L;reflexivity. }
unfold YalJ;rewrite F.
apply(mk_ctxt_code_imp_code_rel2 _ _(strlit "main") (match ALOOKUP YlXP(strlit "main")with Some(_,p)=>p|_=>crepLang.Skip end)).
split;vm_compute;reflexivity.
Qed.
End Qew2.
Module Qew3.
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
Import Qa46.
Import Qa47 Qa49 Qa4A Qa4B Qa4C.
Local Open Scope fmap_scope.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import Qdn7.
Lemma expression_clock_witness {a F} ps price(s:crepSem.state a F)t ctxt l ck st:Yakg ps=Some price ->rels s t ctxt l ->evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->crepSem.clock s=clock st ->ck=price.
Proof. exact(Qa46.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a:N} {F:Type}.
Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n:simulation_within c1 s m -> (forall u,crepSem.evaluate(c1,s)=(None,u) ->simulation_within c2 u(n u)) ->simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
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
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))as(ck2&t2&B2&T2&S1&S2&S3&S4&P2).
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
  Definition Ymtt(s:crepSem.state a F)e(x y:crepLang.prog a) (yes no:N):=match crepSem.eval s e with|Some(panSem.Word w)=>let t:=negb(bool_decide(w=n2w 0))in comparison_cost e+(if t then yes else no)+match crepSem.evaluate((if t then x else y),s)with(None,_)=>1|_=>0 end|_=>0 end.
Theorem branch_simulation(s:crepSem.state a F)e c1 c2 m n:simulation_within c1 s m ->simulation_within c2 s n ->simulation_within(crepLang.If e c1 c2)s(Ymtt s e c1 c2 m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold Ymtt.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
set(c:=if negb(bool_decide(w=n2w 0))then c1 else c2)in H|-*. rewrite H.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose:simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')as(ck2&t1&B&T&Q1&Q2&Q3&Q4&P).
assert(Hbr:forall k,evaluate(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),set_clock(clock t+ (ck1+k))t) =let '(r,s0) :=cut_res l(evaluate(compile ctxt l c,set_clock(clock st+k)st'))in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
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
exists(ck1+ (ck2+1)), (dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1+1)t1))).
split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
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
Theorem declaration_simulation(s:crepSem.state a F)v e prog b: (forall w,crepSem.eval s e=Some w ->let u:=crepSem.set_locals(crepSem.locals s|+ (v,w))s in simulation_within prog u(b u)) ->simulation_within(crepLang.Dec v e prog)s(Yakw s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold Yakw.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as<- _;congruence].
set(sv:=crepSem.set_locals(crepSem.locals s|+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as<- <-.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l p le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1:=set_var tmp(wlab_wloc value)st).
assert(Hvt:vmax ctxt<tmp)by lia.
assert(Hr1:rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)as(ck2&t1&bound&T&Q1&Q2&Q3&Q4&P).
exists(ck1+ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
assert(Hpost: (r0=NONE \/ (exists n,r0=SOME(crepSem.Break n)) \/ (exists n,r0=SOME(crepSem.Continue n))) ->locals_rel ctxt l(crepSem.res_var(crepSem.locals st0) (v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' :locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0&Hn0&Hn0d&_).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t:n0<>tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog) (set_clock(clock st1+ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res]; [left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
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
Theorem while_step s limit: (forall w,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) -> (crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=limit) -> (forall w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s)+YKH r(budget st)<=limit/\ ((r=None \/r=Some(crepSem.Continue 0)) ->simulation_within(crepLang.While e c)st(budget st))) ->simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price YaE4.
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
+injection H as<- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+apply N.eqb_neq in Ec.
set(u:=dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru:rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' :crepSem.eval(crepSem.dec_clock s)e=SOME(panSem.Word w))by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne:r<>SOME crepSem.Error)by(intros ->;cbn in H;injection H as<- _;congruence).
assert(nw:w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(YaE4 _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')as(ck2&t2&B2&T&Q1&Q2&Q3&Q4&P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop:forall K,evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,set_clock(clock t+ (ck1+K))t) =match(let '(r,s0) :=cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),set_clock(clock st' +K)st'))in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end)with| (NONE,s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,s) | (SOME(Continue 0),s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,s) | (SOME(Break 0),s) =>cut_res l(NONE,s) | (res,s) => (exit_loop res,s)end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite<- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt:forall r',q=SOME r' ->r' <>TimeOut ->forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2+j))st') = (q,set_clock(clock t2+j)t2))by(intros r' ->Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | |k|k|vs|eid|f]|];subst q.
*congruence.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct k as[|k].
-- injection H as<- <-.
exists(ck1+ (ck2+1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-   injection H as<- <-.
set(u:=set_locals(inter(locals t)l)t).
assert(Hru:rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' :=set_var tmp(Word w)st).
assert(Hl2:locals_rel ctxt l(crepSem.locals s) (locals st'))by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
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
Hypothesis exit_price:forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=budget s.
Hypothesis YaE4:forall s w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s) +YKH r(budget st) <=budget s.
End WhilePrice.
End Qew3.
Module Qew4.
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
Import Qa46.
Import Qa47 Qa48.
Local Open Scope fmap_scope.
Import Qa4D Qdn7.
Section Calls.
Context {a:N} {F:Type}.
Definition priced_execution p(s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck q u,ck<=budget/\ evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\ state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\ globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\ q=nc_res res/\ nc_post ctxt l res s1 u.
Lemma execution_price p s b:priced_execution p s b<->simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q&u&B&E&S&M&G&C& -> &P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u&B&E&S&M&G&C&P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:evaluate(compile ctx live p,set_clock n t)=(q,u) ->evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s:crepSem.state a F)caltyp fname argexps callee handler: (forall p st,call_entry s fname argexps p st ->simulation_within p st callee) -> (forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) ->call_entry s fname argexps p st ->crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->simulation_within(crepLang.Call caltyp fname argexps)s(comparisons argexps+ (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) +callee+YCY caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea; [|injection H as<- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))as[[prog0 newlocals]|]eqn:Elc; [|injection H as<- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns=? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as<- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE=>false|SOME(rts,_) =>negb(ALL_DISTINCT rts)end)eqn:Ert; [injection H as<- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1&R2&R3&R4&R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc&len&Hf&Hlen&_).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt+1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)as(ck1&st2&Eargs&Hgv&S1&S2&S3&S4&S5&Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee:ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta:Yakr(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite<-(N.add_0_r(comparisons argexps));apply Yaks; [apply Yakq;eapply Yakk; [apply Forall_forall;intros;apply Yakl|exact C]|apply Yaku]. }
pose proof(Yakn _ _ delta _ _ _ E).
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
assert(Hfind:forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' :forall k,get_vars nargs(set_clock k st2) =SOME(MAP wlab_wloc args))by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk:crepSem.clock s=clock st2)by apply S1.
assert(Hsub:domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq:forall extra rt1 rt2,evaluate(nested_seq(p++MAP2 Assign nargs les++ [Call rt1(SOME loc)nargs rt2]),set_clock(clock t+ (ck1+extra))t) =let '(r,s0) :=evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2+extra)st2)in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd:forall rts,ALL_DISTINCT rts=true ->ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt+1)) =true)by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s=? 0)eqn:Eck.
{   injection H as<- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YCY];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YCY];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb:=sb0)in*end.
set(tb:=set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb:rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl:ALL_DISTINCT lns=true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_&_&Hm). exact Hm. }
assert(Hm:MAP(crepSem.eval s)argexps=MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' :FLOOKUP(funcs ctxt)fname=SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1:LENGTH ns=LENGTH lns)by lia.
assert(HL2:LENGTH args=LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc(conj Edn(conj Hdl(conj HL1(conj HL2(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))as(C1&C2&C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne:rb<>SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as<- _. congruence. }
assert(entered:call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)Eb Hrbne Hrb)as(raw&q&t1&B2&T0&Q1&Q2&Q3&Q4&Eq&P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq:forall j,q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->q<>SOME TimeOut ->evaluate(body,set_clock(clock st2 - 1+ (ck2+j)) (set_locals env st2)) = (q,set_clock(clock t1+j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0:q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->evaluate(body,set_clock(clock st2 - 1+ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | |k|k|retvs|eid|f]|];cbv beta iota in H;subst q.
- congruence.
-   injection H as<- <-. exists(ck1+ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
- cbn in H. injection H as<- _. congruence.
-   destruct caltyp as[[rts hdl]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs=? LENGTH rts)eqn:Elr;cbn[negb]in H; [|injection H as<- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers; [|injection H as<- _;congruence].
injection H as<- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)as(nl' &Enl&Lnl&Hdom&Hdist).
assert(Hrv:rt_vars(vars ctxt)rts(vmax ctxt+1) =nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X:=set_vars nl' (MAP wlab_wloc retvs) (set_locals(inter(locals st2)l) (set_clock(clock t1+1)t1))).
assert(HX:domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in*. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1+ (ck2+1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2+1)_ env body _ _(Hgv' _) (Hfind _)ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
*split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite<- Elr. reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-   destruct caltyp as[[rts[[eid' ph]|]]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en:=vmax ctxt+1).
set(cpe:=compile ctxt l ph).
set(L2:=inter(locals st2)l).
assert(Hlook:forall k,lookup en(locals(set_var en(Word eid) (set_locals L2(set_clock k t1)))) =SOME(Word eid)).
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
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)as(ck3&q3&t3&B3&T3&W1&W2&W3&W4&Eq3&P3).
assert(Hev:forall E3,evaluate(Seq Tick cpe,set_var en(Word eid) (set_locals L2(set_clock(clock t1+ (1+ck3+E3))t1))) =evaluate(cpe,set_clock(clock th+ (ck3+E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with|- context[(?x=? 0)] =>replace(x=? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with|- evaluate(?p, ?x) =evaluate(?p, ?y) =>replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1+ (ck2+ (1+ck3+0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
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
exists(ck1+ (ck2+ (1+ck3+2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3:domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3+2)t3)with(set_clock(clock(set_clock(clock t3+1)t3) +1) (set_clock(clock t3+1)t3))by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3+1)t3))l) (set_clock(clock t3+1)t3))with(set_clock(clock Y+1)Y)by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in*. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
*injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))), (call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
-- cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))), (call_env[] (set_var(vmax ctxt+1) (Word eid) (set_locals(inter(locals st2)l) (set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
*split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-   injection H as<- <-. exists(ck1+ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
Qed.
End Calls.
End Qew4.
Module Qew5.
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
Import Qa46.
Import Qa47 Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qdn7 Qew3 Qew4.
Section ExecutionGrade.
Context {a:N} {F:Type}.
Definition grader:=crepLang.prog a ->crepSem.state a F ->N.
Definition call_parts(child:grader) (s:crepSem.state a F) (kind:option(list N*option(word a*crepLang.prog a)))name es:=match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with|Some args,Some(ns,p) =>if crepSem.clock s=? 0 then(0,0)else let st:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s)in(child p st,match kind with|Some(_,Some(eid,h)) =>match crepSem.evaluate(p,st)with| (Some(crepSem.Exception ex),u) =>if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0|_=>0 end|_=>0 end) |_,_=> (0,0)end.
Definition loop_grade(body more:crepSem.state a F ->N)e c(s:crepSem.state a F) :=match crepSem.eval s e with|Some(panSem.Word w) =>if negb(bool_decide(w=n2w 0))then if crepSem.clock s=? 0 then 0 else let st:=crepSem.dec_clock s in let '(r,u):=crepSem.evaluate(c,st)in comparison_cost e+body st+YKH r(more u)else comparison_cost e+2|_=>0 end.
Fixpoint grade_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>Yakw s v e(grade_layer lower q) |crepLang.Seq q r=>sequence_price q s(grade_layer lower q s) (grade_layer lower r) |crepLang.If e q r=>Ymtt s e q r(grade_layer lower q s) (grade_layer lower r s) |crepLang.While e q=>loop_grade(grade_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YCY k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>grade_layer(fun _ _=>0) |Datatypes.S n=>grade_layer(execution_grade n)end.
Definition crep_steps p(s:crepSem.state a F) :=execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower:grader)s k name es: (forall p st,crepSem.clock st<crepSem.clock s ->simulation_within p st(lower p st)) ->let '(bc,hc):=call_parts lower s k name es in simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YCY k hc).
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
Lemma layer_sound(lower:grader)cap: (forall p st,crepSem.clock st<cap ->simulation_within p st(lower p st)) ->forall p s,crepSem.clock s<=cap ->simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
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
Lemma execution_grade_sound fuel p s: (N.to_nat(crepSem.clock s)<=fuel)%nat ->simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s:simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End Qew5.
Module Qew6.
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
Import Qa46.
Import Qa48 Qa49 Qa4B Qa4D.
Local Open Scope fmap_scope.
Import Qdn7 Qew3 Qdnk Qew5.
Section Free.
Context {a:N} {F:Type}.
Definition rebate(p:crepLang.prog a):N:=match p with crepLang.Tick|crepLang.Seq crepLang.Tick crepLang.Tick=>1|_=>0 end.
Fixpoint free_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>Yakw s v e(free_layer lower q) |crepLang.Seq q r=>sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r) |crepLang.If e q r=>Ymtt s e q r(free_layer lower q s) (free_layer lower r s) |crepLang.While e q=>loop_grade(free_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YCY k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>free_layer(fun _ _=>0) |Datatypes.S n=>free_layer(free_grade n)end.
Definition free_steps p(s:crepSem.state a F) :=free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End Qew6.
Module Qew7.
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
Import Qa46.
Import Qa48 Qa49 Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qdn7 Qew3 Qew5.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Import Qew6.
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate) |crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post)-rebate q|crepLang.If e q r=>comparison_cost e+N.max(seg q(post+1)) (seg r(post+1)) |crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>(1+fee name+(post-rate)-rate) |Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with|crepLang.Tick=>true|crepLang.Seq x y=>ticks_only x&&ticks_only y|_=>false end.
Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with|crepLang.Tick=>rate-post|crepLang.Seq x y=>surplus x(seg y post)+(if ticks_only x then surplus y post else 0) |crepLang.Dec _ _ x=>surplus x post|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->invoice name p<=fee name/\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+injection E as<- <-;exact(IHp1 _ _ _ L A G).
+exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as<- _;congruence.
Qed.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->g p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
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
all:destruct k as[[rts[[tag h]|]]|];cbn[YCY due]in*.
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
Lemma Ymtu lower p(s:crepSem.state a F)o st:crepSem.evaluate(p,s)=(o,st) ->rebate p<=free_layer lower p s \/o=Some crepSem.TimeOut.
Proof.
destruct p;try solve[intros;left;apply N.le_0_l|intros;left;apply N.le_refl].
destruct p1;try solve[intros;left;apply N.le_0_l].
destruct p2;try solve[intros;left;apply N.le_0_l].
intro A;cbn[free_layer];unfold sequence_price.
rewrite crepSem.evaluate_eqn in A;cbn[crepSem.evaluate_body]in A;rewrite crepSem.fcl_evaluate in A.
rewrite crepSem.evaluate_eqn in A|-*;cbn[crepSem.evaluate_body]in A|-*.
destruct(crepSem.clock s=?0);[right;injection A;auto|left;apply N.le_refl].
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all:cbn[surplus seg free_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yakw. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(Ymtu lower _ _ _ _ A)as Disc.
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
- unfold Ymtt. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T;rewrite E; [specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];destruct outcome as[[| | | | | | ]|];cbn[due]in*;lia.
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
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YKH due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+congruence.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End Qew7.
Module Qew8.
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
Import Qa4E Qa4I.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4J Qew5.
Definition guest_entry_grade input mem k:=crep_steps(crepLang.Call None(strlit "main") []) (YLm(crepSem.set_clock k(YF9 input mem))).
End Qew8.
Module Qew9.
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
Import Qa46.
Import Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qa4E.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post) |crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1|crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>1+(fee name+(post-rate)-rate) |Some(_,Some(_,h))=>3+(fee name+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->seg p 0<=fee name/\ cycles p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->g p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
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
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YCY due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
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
all:destruct k as[[rts[[tag h]|]]|];cbn[YCY due]in*.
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
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[eapply call_segment;eassumption].
all:cbn[seg grade_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yakw. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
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
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YKH due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End Qew9.
Module QewA.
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
Import Qa4I.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4J Qew9.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))FrontendCrep.crep.
Definition fee_step r(f:funname->N):=let m:=alist_to_fmap(List.map(fun p=>(fst p,seg f r(snd p)0))prgs)in fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee28:=fees 28 8.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=andb(N.leb(seg f 28(snd p)0) (f(fst p))) (N.leb(cycles f 28(snd p))28).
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
Theorem guest_entry_grade_bound input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(YF9 input mem))=(r,u) ->r<>Some crepSem.Error ->guest_entry_grade input mem k<=28*(k-crepSem.clock u).
Proof.
intros E ok. set(s:=crepSem.set_clock k(YF9 input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YLm s)=(r,YLm u))in run.
pose proof(crep_steps_bound fee28 28 _ rate28(crepLang.Call None(strlit "main") []) (YLm s)r(YLm u))as B.
assert(C:crepSem.code(YLm s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep)).
{ unfold YLm;cbn[crepSem.code crepSem.set_code]. change(crepSem.code s)with(crepSem.code(YF9 input mem)).
rewrite YalH;reflexivity. }
specialize(B C(N.le_0_l _)run ok).
assert(Z:seg fee28 28(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee28(strlit "main")-28)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 checked_table). }
rewrite Z,N.add_0_l in B. exact B.
Qed.
End QewA.
Module QewB.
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
Import Qdmm.
Section Raw.
Variable sizes:spt N.
Context {a:N} {c ffi_t:Type}.
Implicit Types s t:state a c ffi_t.
Definition allowance(b:bool)(r:option(result a)):N:=if b&&negb(bad_fun_return r)then 1 else 0.
Lemma allowance_cap b r:allowance b r<=1.
Proof. unfold allowance;destruct(_&&_);lia. Qed.
Lemma known_regs(s:state a c ffi_t) (d:(N+N)%type) (rr:fmap N(word_loc a))p:valid sizes s ->find_code d rr(code s)=Some p ->legal sizes true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(YlXI sizes s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(YlXI sizes s _ _ V)|discriminate].
Qed.
Lemma with_stack_space(t:state a c ffi_t) :set_stack_space(stack_space t)t=t.
Proof. destruct t;reflexivity. Qed.
Lemma related_clock i s t:state_rel i s t ->clock t=clock s.
Proof. intros(cd&_& -> &_);reflexivity. Qed.
Ltac raw_bound:=try solve[apply N.le_0_l];try match goal with H:2*_<=_+allowance true ?r|-_=>pose proof(allowance_cap true r)end;try match goal with H:2*_<=_+allowance(negb ?d) ?r|-_=>pose proof(allowance_cap(negb d)r)end;try match goal with H:2*_<=_+allowance ?z NONE|-_=>replace(allowance z NONE)with 0 in H by(destruct z;reflexivity)end;repeat match goal with H:state_rel ?i ?u ?v|- _=>let X:=fresh in pose proof(related_clock i u v H)as X;clear H end;repeat match goal with H:evaluate(_,?u)=(_,?v) |- _=>let X:=fresh in pose proof(evaluate_clock _ _ _ _ H)as X;clear H end;unfold dec_clock,empty_env in*;stk_fields;cbn[clock set_code set_clock set_stack_space set_var set_regs]in*;lia.
Definition raw_post(b:bool) (i:spt N) (r:option(result a)) (s1 t:state a c ffi_t) (q:prog a) :Prop:=exists ck t1 k1,2*ck<=clock t-clock s1+allowance b r/\ state_rel i s1 t1/\ evaluate(q,set_clock(clock t+ck)t) = (r,set_stack_space k1 t1) /\ (r<>SOME TimeOut/\ r<>SOME(Halt(Word(n2w 2))) ->k1=stack_space t1).
Lemma simple_price b i(p:prog a)s t r s1:simple p=true ->evaluate(p,s) = (r,s1) ->state_rel i s t ->raw_post b i r s1 t p.
Proof.
intros Hs He Hr. destruct(state_rel_inv _ _ _ Hr)as(c0& -> &Hr').
destruct(evaluate_simple_set_code p s r s1 c0 Hs He)as[Ec E].
exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr' Ec).
- rewrite N.add_0_r,set_clock_clock,E. f_equal.
- intros _;reflexivity.
Qed.
Lemma same_code_price b i(q:prog a)s s1 c0 r:state_rel i s(set_code c0 s) ->code s1=code s ->evaluate(q,set_code c0 s) = (r,set_code c0 s1) ->raw_post b i r s1(set_code c0 s)q.
Proof.
intros Hr Ec E. exists 0, (set_code c0 s1), (stack_space s1). split; [raw_bound|]. split; [|split].
- exact(state_rel_same_code _ _ _ _ Hr Ec).
- rewrite N.add_0_r,set_clock_clock,E. reflexivity.
- intros _;reflexivity.
Qed.
Theorem raw_simulation:forall(x:prog a*state a c ffi_t)t i r s1,evaluate x= (r,s1) ->r<>SOME Error ->state_rel i(snd x)t ->forall b,valid sizes(snd x) ->legal sizes b(fst x)=true ->raw_post b i r s1 t(comp_top i(fst x)) /\ raw_post b i r s1 t(comp i(fst x)).
Proof.
intros x;induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
intros t i r s1 He Hr Hrel b V Legal;cbn[fst snd]in*.
destruct(simple p)eqn:Hs.
{ destruct(simple_comp i p Hs)as[E1 E2];rewrite E1,E2;split;eapply simple_price;eauto. }
destruct p;try discriminate Hs;cbn[legal]in Legal.
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
pose proof Hr' as(c1&D&Ec1&O&L). apply(f_equal code)in Ec1;cbn in Ec1;subst c1.
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct o as[[rh[lr[l1 l2]]]|].
2: {   cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (Call NONE s0 o0))by(split;exact G).
destruct(find_code s0(regs s) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' &Oi' &Ef').
destruct(negb(bool_decide(o0=NONE)))eqn:Eh; [injection He as<- <-;congruence|].
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Eh,Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock s))as[res s']eqn:Ev.
destruct(bad_fun_return res)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hlt:eval_lt(prog0,dec_clock s) (Call NONE s0 o0,s))by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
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
enough(G:raw_post b i r s1(set_code cd s) (Call(Some(comp i rh, (lr, (l1,l2))))s0 h'))by(assert(Hc:comp i(Call(Some(rh, (lr, (l1,l2))))s0 o0) =Call(Some(comp i rh, (lr, (l1,l2))))s0 h')by(subst h';destruct o0 as[[? [? ?]]|];reflexivity);cbn[comp_top];rewrite Hc;split;exact G).
destruct(find_code s0(regs s \\ lr) (code s))as[prog0|]eqn:Ef; [|injection He as<- <-;congruence].
destruct(find_code_rel _ _ _ _ _ _ Hr' Ef)as(i' &Oi' &Ef').
destruct(clock s=? 0)eqn:Ez.
{ injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode. rewrite Ef',Ez;reflexivity. }
apply N.eqb_neq in Ez. rewrite fix_clock_evaluate in He.
destruct(evaluate(prog0,dec_clock(set_var lr(Loc l1 l2)s)))as[res s2]eqn:Ev.
assert(Hres:res<>SOME Error)by(intros ->;injection He as<- <-;congruence).
assert(Hcs:clock(dec_clock(set_var lr(Loc l1 l2)s)) <clock s)by(unfold dec_clock;rewrite clock_set_clock';change(clock(set_var lr(Loc l1 l2)s))with(clock s);lia).
assert(Hlt:eval_lt(prog0,dec_clock(set_var lr(Loc l1 l2)s)) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))by(apply eval_lt_clock;exact Hcs).
assert(Hd:state_rel i' (dec_clock(set_var lr(Loc l1 l2)s)) (set_code cd(dec_clock(set_var lr(Loc l1 l2)s))))by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s2 Ev Hres Hd true V(known_regs s _ _ _ V Ef))as[(ck&t1&k1&Bk1&R&E&K)_].
cbn[fst FST]in E;autorewrite with stkcode in E.
pose proof(evaluate_clock _ _ _ _ Ev)as Hcl.
assert(O2:state_ok i(code s2))by(apply(state_ok_mono _(code(dec_clock(set_var lr(Loc l1 l2)s)))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))]).
assert(R' :state_rel i s2 t1)by(apply(state_rel_reindex i'); [exact R|exact O2]).
  assert(Tcall:forall ck',evaluate(Call(Some(comp i rh, (lr, (l1,l2))))s0 h',set_clock(clock(set_code cd s) +ck') (set_code cd s)) =match evaluate(comp_top i' prog0,set_code cd(set_clock(clock(dec_clock(set_var lr(Loc l1 l2)s)) +ck') (dec_clock(set_var lr(Loc l1 l2)s))))with| (SOME(Result x),s3) =>if negb(bool_decide(x=Loc l1 l2))then(SOME Error,s3)else evaluate(comp i rh,s3) | (SOME(Exception x),s3) =>match h' with|NONE=> (SOME(Exception x),s3) |SOME(h, (l1,l2)) =>if negb(bool_decide(x=Loc l1 l2))then(SOME Error,s3)else evaluate(h,s3)end| (NONE,s3) => (SOME Error,s3) | (SOME(Break _),s3) => (SOME Error,s3) | (SOME(Continue _),s3) => (SOME Error,s3) | (res,s3) => (res,s3)end).
{ intros ck'. rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode.
rewrite regs_set_clock,Ef',clock_set_clock'.
replace(clock s+ck' =? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite call_state by exact Ez. rewrite fix_clock_evaluate. reflexivity. }
destruct res as[[x|x|n|n|w| |f|]|];try(injection He as<- <-;congruence);try congruence.
+destruct(bool_decide(x=Loc l1 l2))eqn:Ex;cbn[negb]in He; [|injection He as<- <-;congruence].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2:eval_lt(rh,s2) (Call(Some(rh, (lr, (l1,l2))))s0 o0,s))by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr R' b(YlXH sizes _ _ _ _ Ev V) (proj1(andb_prop _ _ Legal)))as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:SOME(Result x) <>SOME TimeOut)by discriminate.
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
autorewrite with stkcode in E3. rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite Tcall,E3,Ex. exact E2.
+subst h'. destruct o0 as[[h[k1' k2']]|];cbn beta iota in He|- *.
*destruct(bool_decide(x=Loc k1' k2'))eqn:Ex;cbn[negb]in He; [|injection He as<- <-;congruence].
assert(Hk:k1=stack_space t1)by(apply K;split;discriminate). subst k1.
rewrite with_stack_space in E.
assert(Hlt2:eval_lt(h,s2) (Call(Some(rh, (lr, (l1,l2))))s0(Some(h, (k1',k2'))),s))by(apply eval_lt_clock;lia).
destruct(IH _ Hlt2 _ i r s1 He Hr R' b(YlXH sizes _ _ _ _ Ev V) (proj2(andb_prop _ _ Legal)))as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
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
-   pose proof(andb_prop _ _(proj2(andb_prop _ _ Legal)))as[LeftP RightP].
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
{ destruct(N.eq_dec(clock s') (clock s))as[Ec|Ec]; [right;split; [exact Ec|cbn[psize fst];lia]|left;cbn[snd];lia]. }
destruct(IH _ Hlt2 _ i r s1 He Hr R b(YlXH sizes _ _ _ _ Ev V)RightP)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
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
destruct(LENGTH(stack s) <? stack_space s+k)eqn:Elen; [injection Ev as<- <-;injection He as<- <-;congruence|].
injection Ev as<- <-. apply N.ltb_ge in Elen.
  rewrite evaluate_eqn in He;cbn[evaluate_body find_code]in He.
change(code(set_stack_space(stack_space s+k)s))with(code s)in He.
rewrite Eq, (proj2(bool_decide_spec(@NONE(prog a* (N*N)) =NONE))eq_refl)in He. cbn[negb]in He.
change(clock(set_stack_space(stack_space s+k)s))with(clock s)in He.
set(s'' :=set_stack_space(stack_space s+k)s)in He.
assert(Hcd:forall X:state a c ffi_t,code X=cd ->sptree.lookup dest(code X) =SOME(Seq(StackAlloc l) (comp i' q)))by(intros X ->;exact Eq').
destruct(clock s=? 0)eqn:Ez.
{   injection He as<- <-. apply N.eqb_eq in Ez.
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
rewrite(ev_seq_some _ _ _(empty_env(set_code cd s))TimeOut)by(rewrite ev_tick;stk_fields;rewrite Ez;reflexivity).
reflexivity.
+intros[H _];congruence. }
apply N.eqb_neq in Ez.
rewrite fix_clock_evaluate in He.
rewrite(evaluate_eqn(Seq(StackAlloc l)q))in He;cbn[evaluate_body]in He;rewrite fix_clock_evaluate in He.
rewrite(ev_stackalloc l(dec_clock s'')Eus)in He.
replace(stack_space(dec_clock s''))with(stack_space s+k)in He by reflexivity.
destruct(stack_space s+k<? l)eqn:Ea.
{   cbn beta iota in He;cbn[bad_fun_return]in He. injection He as<- <-.
apply N.ltb_lt in Ea.
replace(l=? k)with false by(symmetry;apply N.eqb_neq;lia).
replace(l<? k)with false by(symmetry;apply N.ltb_ge;lia).
exists 0, (set_code cd(empty_env(dec_clock s''))), (stack_space s). split; [raw_bound|]. split; [|split].
+apply(state_rel_same_code _ _ _ _ Hr');reflexivity.
+rewrite N.add_0_r,set_clock_clock.
rewrite(ev_seq_none _ _ _(dec_clock(set_code cd s)))by(rewrite ev_tick;replace(clock(set_code cd s) =? 0)with false by(symmetry;apply N.eqb_neq;exact Ez);reflexivity).
rewrite(ev_seq_some _ _ _(empty_env(dec_clock(set_code cd s))) (Halt(Word(n2w 2))))by(rewrite ev_stackalloc by exact Eus;replace(stack_space(dec_clock(set_code cd s)) <? l - k)with true by(symmetry;apply N.ltb_lt;unfold dec_clock;stk_fields;lia);reflexivity).
reflexivity.
+intros[_ H];congruence. }
apply N.ltb_ge in Ea. cbn beta iota in He.
set(s3:=set_stack_space(stack_space s+k - l) (dec_clock s''))in He.
destruct(evaluate(q,s3))as[res2 s4]eqn:Eq3.
destruct(bad_fun_return res2)eqn:Eb;injection He as<- <-; [congruence|].
assert(Hc3:clock s3=clock s - 1)by reflexivity.
assert(Hlt3:eval_lt(q,s3) (Seq(StackFree k) (Call NONE(inl dest)NONE),s))by(apply eval_lt_clock;rewrite Hc3;lia).
assert(Hd3:state_rel i' s3(set_code cd s3))by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
pose proof(proj1 V _ _ Eq)as Safe.
unfold YlXG in Safe;cbn[legal]in Safe.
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
replace(clock(set_clock(clock(set_code cd s) +ck2) (set_code cd s)) =? 0)with false by(symmetry;apply N.eqb_neq;stk_fields;lia).
replace(dec_clock(set_clock(clock(set_code cd s) +ck2) (set_code cd s)))with(set_code cd(set_clock(clock s3+ck2)s3)).
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+apply N.ltb_lt in E2'.
exists ck2,t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
match goal with|- context[evaluate(Seq(StackFree ?n) ?p2, ?X)] =>rewrite(ev_seq_none _ p2 X _(ev_stackfree n X Eus ltac:(unfold set_clock,set_code;cbn[stack_space stack];lia)))end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with|- context[(clock ?X=? 0)] =>replace(clock X=? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with|- context[evaluate(comp i' q,dec_clock ?X)] =>replace(dec_clock X)with(set_code cd(set_clock(clock s3+ck2)s3))end.
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
+apply N.ltb_ge in E2'. assert(Hlk:k<l)by(apply N.eqb_neq in E1;lia).
assert(Ad:allowance b res2=1/\ allowance(negb(receives dest))res2=0).
{ pose proof(proj1(andb_prop _ _ Legal))as Edge;unfold YlXF in Edge.
cbn[dest_case]in Edge.
destruct(lookup dest sizes)as[sz|]eqn:Sz;[|discriminate].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as[[Z _]_];apply N.eqb_eq in Z;subst sz.
rewrite N.leb_gt in* ||idtac.
destruct(l<=?k)eqn:Lt;[apply N.leb_le in Lt;lia|].
destruct b,(receives dest);try discriminate Edge;unfold allowance;rewrite Eb;auto. }
exists(ck2+1),t2,k2. split; [raw_bound|]. split; [exact R2'|split; [|exact K2]].
rewrite(ev_seq_none _ _ _(dec_clock(set_clock(clock(set_code cd s) + (ck2+1)) (set_code cd s))))by(rewrite ev_tick;replace(clock(set_clock(clock(set_code cd s) + (ck2+1)) (set_code cd s)) =? 0)with false by(symmetry;apply N.eqb_neq;stk_fields;lia);reflexivity).
match goal with|- context[evaluate(Seq(StackAlloc ?n)_, ?X)] =>rewrite(ev_seq_none _ _ _(set_stack_space(stack_space X - n)X))by(rewrite ev_stackalloc by exact Eus;replace(stack_space X<? n)with false by(symmetry;apply N.ltb_ge;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[stack_space];lia);reflexivity)end.
erewrite ev_rawcall by(apply Hcd;reflexivity).
match goal with|- context[(clock ?X=? 0)] =>replace(clock X=? 0)with false by(symmetry;apply N.eqb_neq;unfold dec_clock,set_clock,set_code,set_stack_space;cbn[clock];lia)end.
match goal with|- context[evaluate(comp i' q,dec_clock ?X)] =>replace(dec_clock X)with(set_code cd(set_clock(clock s3+ck2)s3))end.
*rewrite E2,Eb;reflexivity.
*subst s3 s'';unfold dec_clock;apply state_eq_fields;stk_fields;try reflexivity;lia.
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[x|]eqn:Ex; [|injection He as<- <-;congruence].
destruct(get_var_imm r0 s)as[y|]eqn:Ey; [|injection He as<- <-;congruence].
cbn[comp_top comp].
destruct(wordSem.word_cmp c0 x y)as[[|]|]eqn:Ec; [| |injection He as<- <-;congruence]; [assert(Hlt:eval_lt(p1,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia) |assert(Hlt:eval_lt(p2,s) (If c0 n r0 p1 p2,s))by(apply eval_lt_psize;cbn[psize];lia)]; (destruct(IH _ Hlt(set_code cd s)i r s1 He Hr Hr' b V ltac:(cbn[fst];apply andb_prop in Legal;tauto))as[_(ck&t1&k1&Bk1&R&E&K)];enough(G:raw_post b i r s1(set_code cd s) (If c0 n r0(comp i p1) (comp i p2)))by(split;exact G);exists ck,t1,k1;split; [raw_bound|split; [exact R|split; [|exact K]]];rewrite evaluate_eqn;cbn[evaluate_body];rewrite get_var_set_clock,get_var_imm_set_clock,get_var_set_code,get_var_imm_set_code,Ex,Ey,Ec;exact E).
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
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
assert(Hk:k1=stack_space t1)by(apply K;destruct(cont_loop_IMP res Ecl)as[->| ->];split;discriminate).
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
assert(Hlt2:eval_lt(STOP(Loop p),dec_clock s') (Loop p,s))by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i(dec_clock s') (dec_clock t1))by(subst t1;rewrite dec_clock_set_code;apply(state_rel_same_code _ _ _ _ R);reflexivity).
destruct(IH _ Hlt2 _ i r s1 He Hr Hd b(YlXH sizes _ _ _ _ Ev V)Legal)as[_(ck2&t2&k2&Bk2&R2&E2&K2)].
cbn[fst FST]in E2;unfold STOP in E2;cbn[comp]in E2.
exists(ck+ck2),t2,k2. split; [raw_bound|]. split; [exact R2|split; [|exact K2]].
assert(Hnt:res<>SOME TimeOut)by(destruct(cont_loop_IMP res Ecl)as[->| ->];discriminate).
pose proof(evaluate_add_clock ck2 _ _ _ _(conj E Hnt))as E3.
rewrite clock_set_clock',set_clock_set_clock, <- N.add_assoc in E3.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,E3,Ecl,clock_set_clock'.
assert(Hc1:clock t1=clock s')by(subst t1;reflexivity).
replace(clock t1+ck2=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by lia. unfold STOP;exact E2.
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
cbn[comp_top comp];enough(G:raw_post b i r s1(set_code cd s) (JumpLower n n0 n1))by(split;exact G).
rewrite evaluate_eqn in He;cbn[evaluate_body]in He.
destruct(get_var n s)as[[x|]|]eqn:Ex;try(injection He as<- <-;congruence).
destruct(get_var n0 s)as[[y|]|]eqn:Ey;try(injection He as<- <-;congruence).
destruct(word_cmp Lower x y)eqn:Ec.
2: { injection He as<- <-. apply same_code_price; [exact Hr'|reflexivity|].
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite Ex,Ey,Ec;reflexivity. }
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
assert(Hlt:eval_lt(prog0,dec_clock s) (JumpLower n n0 n1,s))by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(YlXI sizes s _ _ V El))as[(ck&t1&k1&Bk1&R&E&K)_].
exists ck,t1,k1. split; [raw_bound|]. split; [|split; [|exact K]].
+apply(state_rel_reindex i'); [exact R|].
apply(state_ok_mono _(code(dec_clock s))); [exact O|exact(proj2(evaluate_mono _ _ _ _ Ev))].
+cbn[FST fst]in E;autorewrite with stkcode in E.
rewrite evaluate_eqn;cbn[evaluate_body];autorewrite with stkcode;rewrite ?get_var_set_clock,Ex,Ey,Ec.
cbn[find_code];rewrite El',clock_set_clock'.
replace(clock s+ck=? 0)with false by(symmetry;apply N.eqb_neq;lia).
rewrite dec_clock_add by exact Ez. rewrite E,Eb. reflexivity.
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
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
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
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
-   destruct(state_rel_inv _ _ _ Hrel)as(cd& -> &Hr').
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
assert(Hlt:eval_lt(body,dec_clock s) (RawCall n,s))by(apply eval_lt_clock;unfold dec_clock;rewrite clock_set_clock';lia).
assert(Hd:state_rel i' (dec_clock s) (set_code cd(dec_clock s)))by(apply(state_rel_reindex i); [apply(state_rel_same_code _ _ _ _ Hr');reflexivity|exact Oi']).
destruct(IH _ Hlt _ i' res s' Ev Hr Hd true V(proj2(andb_prop _ _(proj2(andb_prop _ _(YlXI sizes s _ _ V El))))))as[_(ck&t1&k1&Bk1&R&E&K)].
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
Theorem raw_entry {a c F} ds(s:state a c F)start k r u:ALL_DISTINCT(MAP FST ds) ->code s=fromAList ds ->valid(collect_info ds LN)s ->evaluate(Call None(inl start)None,set_clock k s)=(r,u) ->r<>Some Error ->exists fuel v,2*fuel<=3*k/\ evaluate(Call None(inl start)None,set_clock fuel(set_code(fromAList(compile ds))s))=(r,v) /\ ffi v=ffi u.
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
destruct(raw_simulation i(Call NONE(inl start)NONE,set_clock k s)_ i r u E Hr Hrel false V eq_refl)as[(ck&t1&k1&B&R&run&_)_].
exists(k+ck),(set_stack_space k1 t1). change(2*ck<=k-clock u+0)in B. split; [lia|].
split; [exact run|]. destruct R as(cd&_& -> &_);reflexivity.
Qed.
End QewB.
Module QewC.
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
Import Qdmm.
Definition approved:=List.forallb(fun t=>YlXG idx(fst t) (snd t))ds.
Eval vm_compute in List.map fst(List.filter(fun t=>negb(YlXG idx(fst t) (snd t)))ds).
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
End QewC.
Module QewD.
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
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import FrontendWords.
Import Qa4M.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4Y.
Import Qa4Z.
Import stackSem.
Import ExactAllocation.
Import Qa4e Qa3x Qa4f AllocationInit Qa4g.
Import Qa4h.
  Import QdNu Qdmj Qdmk.
Theorem stack_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yklx allocated out events n ->exists fuel wr v,fuel<=2*n+10/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel t)=(OPTION_MAP gc.compile_result wr,v) /\ YYh wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated related safe cost.
destruct cost as(k&r&u&bound&run&answer&obs).
change(wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k allocated)=(r,u))in run.
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(safe _ _ _ run)as(mx&depth&fits).
destruct(Qdmk.priced_entry ac first_name(wordSem.set_clock k allocated)regs r u(stackSem.set_clock k t)lens YlXE eq_refl(conj run(conj ok(comp_semantics.state_rel_with_clock _ _ _ _ _ _ _ related))))as(extra&v&z&cost&exec&nz1&nz2&post).
change(extra<=k+10)in cost. change(stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock(k+extra)t)=(z,v))in exec.
destruct(decide(OPTION_MAP gc.compile_result r=z))as[<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists(k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite<- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as(_&_&over). rewrite depth in over;cbn in over;lia.
Qed.
Theorem guest_half_entry {c} (t:stackSem.state 64 c HostMemory)k r u:stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) -> (forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock k t)=(r,u) ->r<>Some stackSem.Error ->exists fuel v,2*fuel<=3*k/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok. rewrite<- RawCalls.rawCalls_eq.
eapply QewB.raw_entry; [|exact code| |exact E|exact ok].
- vm_compute;reflexivity.
- split;[|exact Empty]. intros d p H;rewrite code,sptree.lookup_fromAList in H.
apply ALOOKUP_In in H.
pose proof QewC.approved_ok as G.
unfold QewC.approved in G;rewrite List.forallb_forall in G.
exact(G(d,p)H).
Qed.
Theorem raw_run_word {c} ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) -> (forall i,fst(snd(stackSem.compile_oracle t i))=[]) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yklx allocated out events n ->exists fuel wr v,fuel<=3*n+15/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stackSem.set_code(fromAList RawCalls.rawCalls)t))=(OPTION_MAP gc.compile_result wr,v) /\ YYh wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct(stack_run_word ac regs lens w t out events n rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(guest_half_entry t k _ u codeT Empty run ok)as(fuel&v&Z&exec&trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens(w:wordSem.state 64(N*c)HostMemory) (t:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in stackSem.code t=fromAList(snd(snd(snd Stack.stackResult))) ->let raw:=stackSem.set_code(fromAList RawCalls.rawCalls)t in stack_allocProof.CI rest conf raw -> (forall i,fst(snd(stackSem.compile_oracle raw i))=[]) ->state_rel.state_rel ac regs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yklx allocated out events n ->exists fuel wr v,fuel<=3*n+15/\ stackSem.evaluate(stackLang.Call None(inl first_name)None,stackSem.set_clock fuel(stack_allocProof.tr rest gcfn conf(stackSem.regs raw)raw))=(OPTION_MAP gc.compile_result wr,v) /\ YYh wr out/\ events=io_events(stackSem.ffi v).
Proof.
intros allocated codeT raw invariant oracle rel safe cost.
destruct(raw_run_word ac regs lens w t out events n codeT oracle rel safe cost)as(k&wr&u&bound&run&answer&obs).
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ answer). }
destruct(Yalu rest gcfn conf raw first_name k _ u invariant(allocation_guest_table raw eq_refl oracle)run ok)as(v&exec&trace).
exists k,wr,v. split; [exact bound|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.
Theorem renamed_run_word {c} co rename_oracle bm space nregs lens(w:wordSem.state 64(N*c)HostMemory) (s:stackSem.state 64 c HostMemory)out events n:let allocated:=wordSem.set_code(fromAList WordPipeline.optimized)w in let oracle:= (I ## (MAP(@stack_alloc.prog_comp 64) ## I)) ∘ co in let removed:=stack_namesProof.make_init YRG(fromAList StackRemoval.removed)rename_oracle s in let before:=stack_removeProof.make_init_any YJR YE4 bm space oracle false(asm.addr_offset ac)YAN(fromAList StackAllocation.allocated)removed in let t:=guest_raw_input co before in stack_removeProof.discharge_these false(asm.addr_offset ac)YJR YE4 YAN bvl_to_bvi.InitGlobals_location oracle StackAllocation.allocated removed ->stack_removeProof.propagate_these removed bm space -> (forall i,FST(SND(co i))=[]) ->code s=fromAList StackNames.renamed ->compile_oracle s=(I ## (stack_names.compile YRG ## I)) ∘ rename_oracle -> ~use_alloc s -> ~use_store s -> ~use_stack s ->state_rel.state_rel ac nregs 0 0 allocated t lens 0 ->wordSem.word_lang_safe_for_space allocated first_name ->Yklx allocated out events n ->exists fuel wr v,fuel<=3*n+15+1/\ stackSem.evaluate(stackLang.Call None(inl 0)None,set_clock fuel s)=(OPTION_MAP gc.compile_result wr,v) /\ YYh wr out/\ events=io_events(ffi v).
Proof.
intros allocated oracle removed before t D P empty code_ok oracle_ok alloc store stack related safe cost.
set(raw:=stack_allocProof.make_init YXb(fromAList RawCalls.rawCalls)co before).
assert(CI:stack_allocProof.CI(stackSem.compile before)YXb raw).
{ apply Yaly;[apply Yalw,guest_allocation_entries|exact empty|apply stack_removeProof.make_init_any_stack_limit|eapply Yalz;[exact D|exact P]]. }
assert(restore:stack_allocProof.tr(stackSem.compile before) (gc_fun before)YXb(regs raw)raw=before).
{ apply Yalx; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|unfold YXb;rewrite StackAllocation.allocated_eq;apply stack_removeProof.make_init_any_code|apply stack_removeProof.make_init_any_compile_oracle]. }
assert(raw_eq:set_code(fromAList RawCalls.rawCalls)t=raw).
{ unfold t,raw,guest_raw_input,stack_allocProof.make_init. reflexivity. }
destruct(allocated_stack_run_word YXb(stackSem.compile before) (gc_fun before)ac nregs lens w t out events n eq_refl ltac:(rewrite raw_eq;exact CI)empty related safe cost)as(k&wr&u&bound&exec&ans&obs).
rewrite raw_eq,restore in exec.
assert(ok:OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -ans. destruct wr as[[| | | | | | |]|];try discriminate;exact(False_rect _ ans). }
assert(empty':forall i,FST(SND(oracle i))=[]).
{ intro i. change(FST(SND((I ## (MAP(@stack_alloc.prog_comp 64) ## I)) (co i)))=[]). destruct(co i)as[cf[ds bits]]eqn:E;specialize(empty i);rewrite E in empty;cbn in empty;subst ds;reflexivity. }
destruct(renamed_guest_run s oracle rename_oracle bm space k _ u D P empty' code_ok oracle_ok alloc store stack exec ok)as(v&run&trace).
exists(k+1),wr,v. split; [lia|]. split; [exact run|]. split; [exact ans|now rewrite trace].
Qed.
End QewD.
Module QewE.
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa44 Qa45.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4j.
Import Qa4k.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4M.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4n Qa4o QmN.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdNu.
Import QdOI.
  Import QdOK QewD.
Theorem word_renamed_runs:forall n,word_inputs n ->renamed_run_budget(3*n+15+1).
Proof.
intros n cost input gas out events src covered ms R.
specialize(cost input gas out events src covered ms R).
set(w:=unoptimized_word_start input ms).
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
pose proof cost as witness. destruct witness as(k&r&u&bound&E&outcome&trace).
assert(safe:wordSem.word_lang_safe_for_space(compiled_word_start input ms)bvl_to_bvi.InitGlobals_location).
{ eapply installed_safe_for_space;[exact R|exact E|intros ->;exact outcome|intros ->;exact outcome]. }
assert(goal:exists fuel wr v,fuel<=3*n+15+1/\ stackSem.evaluate(stackLang.Call None(inl 0)None,stackSem.set_clock fuel(named_start input ms))=(OPTION_MAP word_to_stackProof.gc.compile_result wr,v) /\ YYh wr out/\ events=io_events(stackSem.ffi v)).
2:{ destruct goal as(fuel&wr&v&B&E1&O&_);exists fuel;split;[exact B|exists wr,v;exact(conj E1 O)]. }
apply(renamed_run_word stack_oracle stack_oracle bitmaps 0 CompilerConfig.regs[]w(named_start input ms)out events n).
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
End QewE.
Module QewF.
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
Import Qa4I.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4L Qa4J.
Import FrontendWords.
Import Qa4M Qa4N.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa4Z.
Import stackSem.
Import ExactAllocation.
Import AllocationInit.
Import Qa4h.
Import QdOE QdOF QdOG.
  Lemma loop_budget_at_clock input mem target_mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YF9 input mem)) ->Ykmy input out cap ->sourceBehaviour input=Terminate out events ->exists fuel r u,fuel<=29*SUC cap/\ loopSem.evaluate(loopLang.Call None(Some first_name) []None,YalM input mem fuel target_mem)=(r,u) /\ YalN r out/\ events=io_events(loopSem.ffi u).
Proof.
intros M T price src.
destruct(Ykn1 input mem out events cap M price src)as(q&v&E&O&_).
assert(ok:q<>Some crepSem.Error)by(intros ->;exact O).
pose proof(QewA.guest_entry_grade_bound _ _ _ _ _ E ok)as grade.
destruct(loop_run_at_clock input mem target_mem out events cap M T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Theorem word_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YF9 input mem)) ->loop_to_wordProof.state_rel(YalM input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->Ykmy input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=29*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k w)=(r,u) /\ YYh r out/\ events=io_events(wordSem.ffi u).
Proof.
intros M T R ret price src.
destruct(loop_budget_at_clock input mem _ out events cap M T price src)as(k&r&u&B&E&O&obs).
set(s:=YalM input mem(wordSem.clock w) (wordSem.memory w))in*.
assert(ok:r<>Some loopSem.Error)by(intros ->;exact O).
assert(locals_ok:loop_to_wordProof.locals_rel(@LN N) (loopSem.locals(loopSem.set_clock k s)) (wordSem.locals(wordSem.set_clock k w))).
{ split; [split; [intros;exact Logic.I|intros x y[Hx _];destruct Hx]|].
split;intros ? ? bad;discriminate. }
destruct(loop_to_wordProof.compile_correct(loopLang.Call None(Some first_name) []None) (loopSem.set_clock k s)r u(wordSem.set_clock k w)LN(Loc 1 0) (0,0))as(v&wr&run&ff&post).
{ split; [exact E|]. split; [exact ok|]. split; [apply loop_to_wordProof.state_rel_with_clock,R|].
split; [exact locals_ok|]. split; [exact ret|]. split; [vm_compute;intuition congruence|].
split; [discriminate|intros x Hx;destruct Hx]. }
exists k,wr,v;split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as[[vs|exc|bn|cn| |f|]|];try contradiction;cbn[YalN]in O.
- destruct post as(_& -> &_);split; [reflexivity|exact O].
- subst wr;exact O.
Qed.
Theorem optimized_run_at_clock {c} input mem(w:wordSem.state 64 c HostMemory)out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem(wordSem.memory w) (crepSem.memaddrs(YF9 input mem)) ->loop_to_wordProof.state_rel(YalM input mem(wordSem.clock w) (wordSem.memory w))w ->lookup 0(wordSem.locals w)=Some(Loc 1 0) ->wordSem.code w=fromAList FrontendWords.words ->wordSem.stack w=[] ->word_simpProof.gc_fun_const_ok(wordSem.gc_fun w) ->Ykmy input out cap ->sourceBehaviour input=Terminate out events ->exists k r u,k<=29*SUC cap/\ wordSem.evaluate(wordLang.Call None(Some first_name) [0]None,wordSem.set_clock k(wordSem.set_code(fromAList WordPipeline.optimized)w))=(r,u) /\ YYh r out/\ events=io_events(wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced src.
destruct(word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced src)as(k&r&u&budget&run&answer&events_ok).
assert(ok:r<>Some wordSem.Error)by(intros ->;exact answer).
destruct(optimized_word_run _ _ _ _ w first_name k r u word_pipeline_eq code stack gc run ok)as(v&compiled&clk&trace&depth).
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
Import wordSem(buffer,buffer_flush,buffer_write,mem_load_byte_aux,mem_store_byte_aux,mem_load_32,mem_store_32,write_bytearray).
Open Scope N_scope.
Import stack_to_labProof.
Open Scope N_scope.
Import Qa3h Qa3j Qa3k Qa3l Qa3m Qa3n Qa3o.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.
Import pan_to_targetProof.
Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.
Import RegisterNameFacts.
Import Qa4h.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.
Import Qa4k.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import PackedWordMemory BootstrapInstalledMemory.
Import Qa4I Qa4J Qa4M.
Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.
Import Qa4n QmN.
Import Challenge NatE.
Import BaselineCertificate.
Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.
Import GasLimit.
Import SourceSemantics Observations.
Import QdOK QdOE.
  Definition covered_clock C:Prop:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->Ykmy input out C.
Theorem clock_word_inputs C:covered_clock C ->word_inputs(29*SUC C).
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize(cost input gas out events src covered).
set(w:=unoptimized_word_start input ms).
assert(ret:lookup 0(wordSem.locals w)=Some(Loc 1 0)).
{ change(lookup 0(insert 0(@Loc 64 1 0)LN)=Some(Loc 1 0));rewrite lookup_insert;destruct(decide(0=0));congruence. }
assert(gc:word_simpProof.gc_fun_const_ok(wordSem.gc_fun w)).
{ change(@word_simpProof.gc_fun_const_ok 64(word_gcFunctions.word_gc_fun YXb));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert(restored:wordSem.set_code(fromAList WordPipeline.optimized)w=compiled_word_start input ms)by reflexivity.
rewrite<- restored. exact(optimized_run_at_clock input Y7V w out events C Yam3(installed_memory_relation input ms R) (installed_loop_relation input ms R)ret eq_refl eq_refl gc cost src).
Qed.
End QewF.
Module QewG.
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
Import Qa4E Qa4I.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4J QdOE QdOF Qdn8 Qew2 Qdo5 Qdn7 Qew5 Qew8.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap YlXP).
Proof.
apply fmap_ext;intro f;unfold billed,YlXP;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem loop_run_at_clock input mem target_mem out events cap(base:N) : (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YF9 input mem)) ->Ykmy input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap in exists ck r u,ck<=guest_entry_grade input mem k/\ evaluate(loopLang.Call None(Some first_name) []None,set_clock(k+ck) (metered_initial input mem base target_mem))=(r,u) /\ YalN r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Ykn1 input mem out events cap source_mem priced src)as(r&u&E&O&obs).
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YF9 input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YLm s)=(r,YLm u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YLm s)t YalJ LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel YalJ(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YF9 input mem)))) (fromAList YlXQ)).
rewrite YalH,simplified_billed;exact Ymts.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,YalK in run.
exists ck,(nc_res r),final;split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m,set_clock(clock(set_clock j z)+m)(set_clock j z)=set_clock(j+m)z)by reflexivity.
unfold t in run;rewrite reset in run. exact run. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End QewG.
Module QewH.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qdo ProtectedGlobal.
Import Q7j QWx Qa7 Qo0 Q6Q.
Import Qa0Z QyP Qar QcGH Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Qcg QdW8 QdZA Qdat QdfQ QdfR QcGG.
Import QdfS QdfV QcGH QCE Qdar QdfW Qesj Qb3x Qs9 Qa7X Q1G Q0P Q6Q QaQ Qa7Z QcGK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma Ymtv(v:panSem.v 64):One=shape_of v ->exists w,v=ValWord w.
Proof. destruct v as[[w]|vs|? ?];intro H;[exists w;reflexivity|discriminate H|discriminate H]. Qed.
Section Arms.
Context {F:Type}.
Local Abbreviation once:=(@YKK F YFo YAk).
Definition fielded(tx arr cnt:word 64)lo hi(hp fp sp:word 64)(s:state 64 F):Prop:=YaH s hp fp sp/\YbD hp fp sp/\Ya s(strlit "tx")tx/\Ya s(strlit "arr")arr/\Yrp s arr(w2n cnt)lo hi/\ w2n tx+400<=w2n arr/\w2n arr+w2n cnt*16<=w2n hp/\hi<=w2n hp/\hi-lo<=YDE.
Definition Ymtw k1 k2 g idx tail:prog 64:=DecCall k1(Comb[One;One])(strlit "tx_list_item")[Var Local(strlit "arr");idx] (DecCall k2(Comb[One;One])g[RField 0(Var Local k1);RField 1(Var Local k1)]tail).
Definition Ymtx g n:=forall(z:state 64 F)p len hp fp sp vs b ls rt,mapped z ->has_heap z ->YaH z hp fp sp ->YbD hp fp sp ->w2n p+w2n len<=w2n hp ->w2n len<=YDE ->vs=[ValWord p;ValWord len] ->lookup_code Yi g vs=Some(b,(ls,rt)) ->YlNl YFo YAk(set_locals ls(dec_clock z))b n.
Lemma Ymty:Ymtx(strlit "decode_access_list")YmqC.
Proof.
intros z p len hp fp sp vs b ls rt M H P O Lim Len ->L;destruct(entry_facts _ _ _ _ _ _ _ _ access_decl L)as(-> & -> &_).
apply YlNn;lazymatch goal with|-YKK _ _ ?st _ _=>refine(YmqG hp fp sp p len st M P O _ _ Lim Len H)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ymtz:Ymtx(strlit "decode_authorizations")YmqD.
Proof.
intros z p len hp fp sp vs b ls rt M H P O Lim Len ->L;destruct(entry_facts _ _ _ _ _ _ _ _ authorizations_decl L)as(-> & -> &_).
apply YlNn;lazymatch goal with|-YKK _ _ ?st _ _=>refine(YmqH hp fp sp p len st M P O _ _ Lim Len H)end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ymu0:Ymtx(strlit "decode_blob_hashes")YlON.
Proof. intros z p len hp fp sp vs b ls rt M H _ _ _ Len Eq L;exact(YlOS YFo z p len vs b ls rt M H Eq Len L). Qed.
Lemma Ymu1 k1 k2 g idx tail n m tx arr cnt lo hi hp fp sp(s:state 64 F):Ymtx g n ->walk fields tail=Some m ->YA(Ymtw k1 k2 g idx tail)<=1000 ->mapped s ->has_heap s ->fielded tx arr cnt lo hi hp fp sp s ->(forall i,eval s idx=Some(ValWord i) ->w2n i<w2n cnt) ->once s(Ymtw k1 k2 g idx tail)(3000+(YlOM+(n+m))).
Proof.
intros En W Few_steps M H(P&O&Tx&A&D&T0&T1&T2&T3)Few;unfold Ymtw;pose proof(w2n_lt hp)as Top.
assert(Arg:forall vs b ls rt,extra.OPT_MMAP(eval s)[Var Local(strlit "arr");idx]=Some vs ->lookup_code Yi(strlit "tx_list_item")vs=Some(b,(ls,rt)) ->exists i,vs=[ValWord arr;ValWord i] /\w2n i<w2n cnt).
{ intros vs b ls rt V L;cbn[extra.OPT_MMAP eval]in V;unfold Ya in A;rewrite A in V;destruct(eval s idx)as[vi|]eqn:I;[|discriminate V];injection V as<-.
destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(_&_&Sh);cbn[List.map snd]in Sh;injection Sh as Sh;destruct(Ymtv vi Sh)as(i& ->).
exists i;split;[reflexivity|exact(Few i eq_refl)]. }
refine(YV3 _ _ _ _ _ _(YlNt YFo YAk k1 _ _ _ _ YlOM(1000+(n+m))s _ _ M H)_).
- intros vs b ls rt V L;rewrite(proj1 M)in L;destruct(Arg _ _ _ _ V L)as(i& -> &Lt);destruct(D(w2n i)Lt)as(p&q&Ds&D1&D2&D3).
rewrite n2w_w2n in Ds;refine(YlOQ YFo s arr i p q lo hi _ _ _ _ M H eq_refl Ds _ _ _ T3 L);lia.
- intros vs b ls rt v z V L Call Mz Hz;rewrite(proj1 M)in L;destruct(Arg _ _ _ _ V L)as(i& -> &Lt);destruct(D(w2n i)Lt)as(p&q&Ds&D1&D2&D3).
rewrite n2w_w2n in Ds;pose proof L as L0;destruct(entry_facts _ _ _ _ _ _ _ _ list_item_decl L)as(-> & -> &_).
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in*end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")i)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhm6 c1 z arr i p q hi v M Ac Ic Ds ltac:(lia)ltac:(lia)Call)as(a&r& -> &R1&R2).
assert(Pre:QtU.framed c1 c1 hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBy _ _ _ _ L0 _ _ _ _ _ _ _ Pre Call)as(_&_&Pm&_).
lazymatch goal with|-YKK _ _ ?st _ _=>set(bound:=st)in*end.
refine(YV3 _ _ _ _ _ _(YlNt YFo YAk k2 _ _ _ _ n m bound _ _ Mz Hz)_).
+intros vs2 b2 ls2 rt2 V2 L1;rewrite(proj1 Mz:code bound=Yi)in L1.
assert(Vs:vs2=[ValWord a;ValWord r]).
{ cbn[extra.OPT_MMAP eval]in V2;unfold bound in V2;cbn[set_var set_locals locals]in V2;rewrite FLOOKUP_UPDATE in V2;destruct(decide _)as[_|Ne]in V2;[|contradiction].
cbn in V2;injection V2 as<-;reflexivity. }
exact(En bound a r hp fp sp vs2 b2 ls2 rt2 Mz Hz Pm O ltac:(lia)ltac:(lia)Vs L1).
+intros vs2 b2 ls2 rt2 v2 z2 _ _ _ Mz2 Hz2;apply(walk_ok YFo YAk fields(YlOL YFo)tail m _ W);[exact Mz2|exact Hz2].
+unfold YA;cbn[operand_steps List.fold_right];lia.
- unfold Ymtw in Few_steps;lia.
Qed.
Lemma Ymu2(s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbCi,s)=(None,t) ->forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Above Low.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ access_decl L)as(-> &_&_).
destruct(YbCQ(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCm _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(Yjx a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Lemma Ymu3 tx arr cnt lo hi hp fp sp next(s t:state 64 F):fielded tx arr cnt lo hi hp fp sp s ->YaH t next fp sp ->YbD next fp sp ->w2n hp<=w2n next ->FLOOKUP(locals t)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->FLOOKUP(locals t)(strlit "arr")=FLOOKUP(locals s)(strlit "arr") -> (forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->fielded tx arr cnt lo hi next fp sp t.
Proof.
intros(P&O&Tx&A&D&T0&T1&T2&T3)Pt Ot Up Lt La Mem;pose proof(w2n_lt hp).
split;[exact Pt|split;[exact Ot|split;[unfold Ya;rewrite Lt;exact Tx|split;[unfold Ya;rewrite La;exact A|split;[|repeat split;first[assumption|lia]]]]]].
apply(descriptors_frame s t arr(w2n cnt)lo hi D ltac:(lia));intros a B1 B2;apply Mem;lia.
Qed.
Lemma Ymu4 tx arr cnt lo hi hp fp sp(s t:state 64 F):mapped s ->fielded tx arr cnt lo hi hp fp sp s ->evaluate(YCk,s)=(None,t) ->exists next,fielded tx arr cnt lo hi next fp sp t.
Proof.
intros M Fi E;pose proof Fi as(P&O&Tx&A&D&T0&T1&T2&T3).
assert(Keep:exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ pose proof E as E1;unfold YCk in E1;rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E1;try discriminate E1.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E1.
2:{ rewrite evaluate_eqn in E1;injection E1 as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhn _ _ _ _ _ _ _ E1)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBy _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YI _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCn bound last _ _ _ _ Mb Pm O Tb ltac:(lia)Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]];intros a A1 A2.
change(memory last a=memory s a);rewrite(Ymu2 bound last _ _ _ _ Mb Pm O Tb ltac:(lia)Body a A1 A2).
apply Below;destruct O as(_&O1&O2&_);lia. }
destruct Keep as(next&P1&O1&Up&Mem);exists next;refine(Ymu3 _ _ _ _ _ _ _ _ _ s t Fi P1 O1 Up _ _ Mem).
- exact(QaN.Ybg(strlit "tx")YCk eq_refl _ _ _ E Logic.I).
- exact(QaN.Ybg(strlit "arr")YCk eq_refl _ _ _ E Logic.I).
Qed.
Definition Ymu5:=match YRk with If _(Seq a(Seq b _))_=>Seq a b|_=>panLang.Skip end.
Definition Ymu6:=match YRk with If _(Seq _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))_=>q|_=>panLang.Skip end.
Definition YHS:exp 64:=match YRk with If _(Seq _(Seq _(DecCall _ _ _[_;e]_)))_=>e|_=>panLang.Const(n2w 0)end.
Example blob_shape:exists a b,Ymu5=Seq a b/\YRk=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w 3)))(Seq a(Seq b(Ymtw(strlit "bl")(strlit "bh")(strlit "decode_blob_hashes")YHS Ymu6)))panLang.Skip/\ YHS=Op asm.Add[Var Local(strlit "k");panLang.Const(n2w 1)].
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Definition Ymu7:=match YZz with If _(DecCall _ _ _ _(DecCall _ _ _ _ q))_=>q|_=>panLang.Skip end.
Example grant_shape:YZz=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w 4)))(Ymtw(strlit "aul")(strlit "au")(strlit "decode_authorizations")(Var Local(strlit "k"))Ymu7)panLang.Skip.
Proof. reflexivity. Qed.
Example access_shape:YbCj=Ymtw(strlit "al")(strlit "acc")(strlit "decode_access_list")(Var Local(strlit "k"))YbCh.
Proof. reflexivity. Qed.
Lemma Ymu8(s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(Ymu5,s)=(None,t) ->YaH t hp fp sp/\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M P Tx Room E;pose proof(w2n_lt hp)as Hfit;destruct(Ya5 _ _ _ _ E)as(a&Scalar&Put).
destruct(YbCZ _ _ _ _(proj1 M)Tx Scalar)as(Ta&MG&val&V&Len).
destruct(Yeo0 a t _ _(tx+n2w 224)%w val(YI _ _ _ _ Scalar M)(Ybj _ _ _ _ Ta)V Put)as(G&Keep).
split;[unfold YaH;rewrite G,(f_equal snd MG:globals a=globals s);exact P|].
intros c L1 L2;rewrite Keep;[exact(f_equal(fun mg=>fst mg c)MG)|rewrite Yq by lia;lia].
Qed.
Definition Ymu9 p:N:=match walk fields p with Some n=>n|None=>0 end.
Definition YmuA:N:=Eval vm_compute in 3000+(YlOM+(YmqC+Ymu9 YbCh)).
Definition YmuB:N:=Eval vm_compute in 1+(Ymu9(match Ymu5 with Seq a _=>a|_=>panLang.Skip end)+(1+(Ymu9(match Ymu5 with Seq _ b=>b|_=>panLang.Skip end)+(3000+(YlOM+(YlON+Ymu9 Ymu6)))))).
Definition YmuC:N:=Eval vm_compute in 3000+(YlOM+(YmqD+Ymu9 Ymu7)).
Definition YmuD:N:=Eval vm_compute in Ymu9 YbCK.
Definition YmuE:N:=100+(YmuA+(YmuB+(YmuC+YmuD))).
Lemma YmuF(s:state 64 F):mapped s ->has_heap s ->once s panLang.Skip 1.
Proof. intros M H;exact(leaf_here YFo YAk panLang.Skip s eq_refl eq_refl M H). Qed.
Lemma seq_run(a b:prog 64)(s u v:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,v) ->evaluate(Seq a b,s)=(None,v).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma equal_guard(s:state 64 F)key c w tag:eval s(Cmp asm.Equal(Var Local key)(panLang.Const c))=Some(ValWord w) ->w<>n2w 0 ->Ya s key tag ->tag=c.
Proof.
intros E Nz T;cbn[eval]in E;unfold Ya in T;rewrite T in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(tag=c))eqn:B in E;[apply bool_decide_spec in B;exact B|injection E as<-;contradiction].
Qed.
Theorem YmuG tx arr cnt lo hi hp fp sp tag(s:state 64 F):mapped s ->has_heap s ->fielded tx arr cnt lo hi hp fp sp s ->Ya s(strlit "t")tag ->(forall k,Ya s(strlit "k")k ->w2n k<=8) ->9<=w2n cnt ->(tag=n2w 3 \/tag=n2w 4 ->11<=w2n cnt) ->once s(Seq YCk after_access)YmuE.
Proof.
intros M H Fi Tg K Nine Late.
assert(C:code s=Yi)by exact(proj1 M).
refine(YV3 _ _ _ _ _ _(seq_here YFo YAk YCk after_access(10+YmuA)(60+(YmuB+(YmuC+YmuD)))s _ _ M H)_);[| |unfold YmuE;lia].
{ refine(YV3 _ _ _ _ _ _(YlOH YFo YAk _ YbCj panLang.Skip YmuA 1 s _ _)_).
- intros w _ _;rewrite access_shape;refine(YV3 _ _ _ _ _ _(Ymu1 _ _ _ _ _ _(Ymu9 YbCh)tx arr cnt lo hi hp fp sp s Ymty _ _ M H Fi _)_);[vm_compute;reflexivity|vm_compute;discriminate| |vm_compute;discriminate].
intros i I;cbn[eval]in I;pose proof(K i I);lia.
- intros _;exact(YmuF s M H).
- unfold YA,YmuA;cbn[operand_steps];lia. }
intros u E Mu Hu;destruct(Ymu4 _ _ _ _ _ _ _ _ s u M Fi E)as(next&Fu).
assert(Tu:Ya u(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YCk eq_refl _ _ _ E Logic.I);exact Tg).
assert(Ku:forall k,Ya u(strlit "k")k ->w2n k<=9).
{ intros k Hk;destruct(classical_dec(tag=n2w 0))as[Z|Nz].
- assert(u=s).
{ unfold YCk in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in Tg;rewrite Tg,Z in E;cbn in E;rewrite evaluate_eqn in E;injection E as<-;reflexivity. }
subst u;pose proof(K k Hk);lia.
- destruct(YhmE s u tag M Tg Nz E)as(k0&Hk0).
assert(Arm:evaluate(YbCj,s)=(None,u)).
{ unfold YCk in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in Tg;rewrite Tg in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(tag=n2w 0))eqn:B in E;[apply bool_decide_spec in B;contradiction|exact E]. }
pose proof(YhI(strlit "k")YbCj 1 eq_refl s k0 Hk0)as Next;rewrite Arm in Next;cbn[snd]in Next;unfold Ya in Hk;pose proof(eq_trans(eq_sym Hk)Next)as Eq;injection Eq as ->.
pose proof(K k0 Hk0);rewrite Yq by(pose proof(w2n_lt(n2w 0:word 64));change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite following_access.
refine(YV3 _ _ _ _ _ _(seq_here YFo YAk YRk(Seq YZz YbCK)(10+YmuB)(30+(YmuC+YmuD))u _ _ Mu Hu)_);[| |lia].
{ destruct blob_shape as(a&b&Bs&Sh&Ix);rewrite Sh.
refine(YV3 _ _ _ _ _ _(YlOH YFo YAk _ _ panLang.Skip YmuB 1 u _ _)_).
- intros w G Nz;pose proof(Late(or_introl(equal_guard _ _ _ _ _ G Nz Tu)))as Many.
pose proof Bs as Bs';unfold Ymu5 in Bs';cbv[YRk after_access prefix_target YbCk YxM Yh guestFn_decode_transaction_rlp body]in Bs'.
injection Bs' as Ea Eb.
refine(YV3 _ _ _ _ _ _(seq_here YFo YAk a _(Ymu9 a) (1+(Ymu9 b+(3000+(YlOM+(YlON+Ymu9 Ymu6)))))u _ _ Mu Hu)_).
+apply(walk_ok YFo YAk fields(YlOL YFo)a);[rewrite<-Ea;vm_compute;reflexivity|exact Mu|exact Hu].
+intros u1 E1 M1 H1;apply seq_here;[apply(walk_ok YFo YAk fields(YlOL YFo)b);[rewrite<-Eb;vm_compute;reflexivity|exact M1|exact H1]| |exact M1|exact H1].
intros u2 E2 M2 H2;pose proof(seq_run _ _ _ _ _ E1 E2)as Run;rewrite<-Bs in Run.
pose proof Fu as(P&O&Tx&A&D&T0&T1&T2&T3).
destruct(Ymu8 u u2 tx next fp sp Mu P Tx ltac:(lia)Run)as(P2&Mem).
refine(Ymu1 _ _ _ _ _ _(Ymu9 Ymu6)tx arr cnt lo hi next fp sp u2 Ymu0 _ _ M2 H2 _ _);[vm_compute;reflexivity|vm_compute;discriminate| |].
*refine(Ymu3 _ _ _ _ _ _ _ _ _ u u2 Fu P2 O ltac:(lia)_ _ Mem);[exact(QaN.Ybg(strlit "tx")Ymu5 eq_refl _ _ _ Run Logic.I)|exact(QaN.Ybg(strlit "arr")Ymu5 eq_refl _ _ _ Run Logic.I)].
*intros i I;rewrite Ix in I;cbn[extra.OPT_MMAP eval]in I;rewrite(QaN.Ybg(strlit "k")Ymu5 eq_refl _ _ _ Run Logic.I)in I.
destruct(FLOOKUP(locals u)(strlit "k"))as[[[k]| |]|]eqn:Kk in I;try discriminate I.
cbn in I;injection I as<-;pose proof(Ku k Kk);lazymatch goal with|-w2n(k+?x)%w<_=>change x with(n2w 1:word 64)end;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite<-Ea,<-Eb;vm_compute;discriminate.
- intros _;exact(YmuF u Mu Hu).
- unfold YA,YmuB;cbn[operand_steps];lia. }
intros v Ev Mv Hv.
refine(YV3 _ _ _ _ _ _(seq_here YFo YAk YZz YbCK(10+YmuC)YmuD v _ _ Mv Hv)_);[| |lia].
2:{ intros z _ Mz Hz;apply(walk_ok YFo YAk fields(YlOL YFo)YbCK);[vm_compute;reflexivity|exact Mz|exact Hz]. }
rewrite grant_shape;refine(YV3 _ _ _ _ _ _(YlOH YFo YAk _ _ panLang.Skip YmuC 1 v _ _)_).
- intros w G Nz.
assert(Tv:Ya v(strlit "t")tag)by(unfold Ya;rewrite(QaN.Ybg(strlit "t")YRk eq_refl _ _ _ Ev Logic.I);exact Tu).
pose proof(equal_guard _ _ _ _ _ G Nz Tv)as Four;pose proof(Late(or_intror Four))as Many;subst tag.
rewrite(YbD7 u Tu)in Ev;injection Ev as<-.
refine(YV3 _ _ _ _ _ _(Ymu1 _ _ _ _ _ _(Ymu9 Ymu7)tx arr cnt lo hi next fp sp u Ymtz _ _ Mv Hv Fu _)_);[vm_compute;reflexivity|vm_compute;discriminate| |vm_compute;discriminate].
intros i I;cbn[eval]in I;pose proof(Ku i I);lia.
- intros _;exact(YmuF v Mv Hv).
- unfold YA,YmuC;cbn[operand_steps];lia.
Qed.
End Arms.
End QewH.
Module QewI.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QbC QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QaO.
Import Qa0Z QyP QaWX Qar QcGF QcGH Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import Q5z Qiw Qcg QdW8 QdZA Qdat QdfQ QdfR QcGG.
Import QdfS QcGH Qa0a QCE Qdar QdfW Qesj Qb3x Qs9 Qa7X Q1G QaQ QewH QdfV QA7 QlY Q0m QcA QaM QkC QcGK Qb3w.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Fixpoint first_marked mk(p:prog 64):option(prog 64):=if mk p:bool then Some p else match p with|Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>first_marked mk q|_=>None end.
Lemma YmuH {F} mk target(u:state 64 F)p s q:caller_path mk target u p s ->first_marked mk p=Some q ->target=q.
Proof. intro Path;induction Path as[Mk|k sh e b s v Mk V Sh Path IH|a b s mid Mk E Path IH|k sh f args b s pc ls rt v mid Mk En E S1 S2 Path IH];intro Q;[destruct target|..];cbn[first_marked]in Q;rewrite Mk in Q;first[injection Q as<-;reflexivity|exact(IH Q)]. Qed.
Fixpoint through(mk mk2:prog 64 ->bool)p:bool:=if mk p then true else negb(mk2 p) &&match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>through mk mk2 q|_=>true end.
Lemma YmuI {F} mk mk2 target target2(x u:state 64 F)p s:caller_path mk target x p s ->through mk mk2 p=true ->caller_path mk2 target2 u target x ->caller_path mk2 target2 u p s.
Proof.
intros Path;induction Path as[Mk|k sh e b s v Mk V Sh Path IH|a b s mid Mk E Path IH|k sh f args b s pc ls rt v mid Mk En E S1 S2 Path IH];intros T P2;[exact P2|..];cbn[through]in T;rewrite Mk in T;apply andb_true_iff in T as(T1&T2);apply negb_true_iff in T1.
- exact(after_dec _ _ _ _ _ _ _ _ _ T1 V Sh(IH T2 P2)).
- exact(Yxi _ _ _ _ _ _ _ T1 E(IH T2 P2)).
- exact(after_bind _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1 En E S1 S2(IH T2 P2)).
Qed.
  Definition YmuJ c m:prog 64:=If(Cmp asm.Equal(Var Local(strlit "t"))(panLang.Const(n2w c)))(panLang.Assign Local(strlit "nfields")(panLang.Const(n2w m)))panLang.Skip.
Definition YmuK:prog 64:=Seq(panLang.Assign Local(strlit "t")(Var Local(strlit "b0")))(Seq(YmuJ 1 11)(Seq(YmuJ 2 12)(Seq(YmuJ 3 14)(YmuJ 4 13)))).
Definition YmuL {F}(s:state 64 F):=exists tag nf:word 64,Ya s(strlit "t")tag/\Ya s(strlit "nfields")nf/\9<=w2n nf/\(tag=n2w 3 \/tag=n2w 4 ->11<=w2n nf).
Lemma YmuM {F} c m(s u:state 64 F)tag nf:c<=4 ->evaluate(YmuJ c m,s)=(None,u) ->Ya s(strlit "t")tag ->Ya s(strlit "nfields")nf ->Ya u(strlit "t")tag/\Ya u(strlit "nfields")(if decide(tag=n2w c)then n2w m else nf).
Proof.
intros Small E T N;unfold YmuJ in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold Ya in T,N;rewrite T in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(tag=n2w c))as[Eq|Ne].
- rewrite(proj2(bool_decide_spec _)Eq)in E;change(evaluate(panLang.Assign Local(strlit "nfields")(panLang.Const(n2w m)),s)=(None,u))in E.
destruct(Yc5 _ _ _ _ E)as(x&X& ->);cbn[eval]in X;injection X as<-;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity].
- destruct(bool_decide(tag=n2w c))eqn:B in E;[apply bool_decide_spec in B;contradiction|].
change(evaluate(panLang.Skip,s)=(None,u))in E;rewrite evaluate_eqn in E;injection E as<-;split;assumption.
Qed.
Lemma YmuN {F}(s u:state 64 F)nf:Ya s(strlit "nfields")nf ->9<=w2n nf ->evaluate(YmuK,s)=(None,u) ->YmuL u.
Proof.
intros N Nine E;destruct(Ya5 _ _ _ _ E)as(s0&A&E1);destruct(Yc5 _ _ _ _ A)as(x&X& ->);cbn[eval]in X;assert(Word_x:exists b,x=ValWord b).
{ destruct(Ya5 _ _ _ _ E1)as(s1&F1&_);unfold YmuJ in F1;rewrite evaluate_eqn in F1;cbn[evaluate_body eval set_var set_locals locals]in F1;rewrite FLOOKUP_UPDATE in F1.
destruct(decide _)as[_|Ne]in F1;[|contradiction];destruct x as[[b]| |];[exists b;reflexivity|discriminate F1|discriminate F1]. }
destruct Word_x as(b& ->).
lazymatch type of E1 with evaluate(_,?st)=_=>assert(T0:Ya st(strlit "t")b)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(N0:Ya st(strlit "nfields")nf)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N)end.
destruct(Ya5 _ _ _ _ E1)as(s1&F1&E2);destruct(YmuM 1 _ _ _ _ _ ltac:(lia)F1 T0 N0)as(T1&N1).
destruct(Ya5 _ _ _ _ E2)as(s2&F2&E3);destruct(YmuM 2 _ _ _ _ _ ltac:(lia)F2 T1 N1)as(T2&N2).
destruct(Ya5 _ _ _ _ E3)as(s3&F3&E4);destruct(YmuM 3 _ _ _ _ _ ltac:(lia)F3 T2 N2)as(T3&N3).
destruct(YmuM 4 _ _ _ _ _ ltac:(lia)E4 T3 N3)as(T4&N4).
do 2 eexists;split;[exact T4|split;[exact N4|]].
repeat match goal with|-context[decide ?P]=>destruct(decide P)end;split;try solve[assumption|vm_compute;discriminate|intros _;vm_compute;discriminate];intros[Eq|Eq];contradiction.
Qed.
Section Decoder.
Context {F:Type}.
Local Abbreviation once:=(@YKK F YFo YAk).
Definition YmuO(o:option N):N:=match o with Some n=>n|None=>0 end.
Definition YmuP:N:=Eval vm_compute in YmuO(spine fields YbCk YmuE after_slices).
Theorem YmuQ tx h cnt lo hi hp fp sp(s:state 64 F):mapped s ->has_heap s ->Yth small s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n h ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) ->Yrp s h(w2n cnt)lo hi ->hi<=w2n h ->w2n h+w2n cnt*16<=w2n hp ->hi-lo<=YDE ->YmuL s ->once s after_slices YmuP.
Proof.
intros M H Good P O Tx T0 Lst D Hi T1 Len(tag&nf0&Tg&Nf0&Nine&Late).
refine(spine_ok YFo YAk fields(YlOL YFo)YbCk YmuE after_slices YmuP s _ M H _);[vm_compute;reflexivity|].
intros target pre Path Mp Hp;assert(target=Seq YCk after_access)as->by(exact(YmuH _ _ _ _ _ _ Path eq_refl)).
destruct(YfS _ _ _ _ _ Path)as(z&Run&Same).
destruct(YeoB s z tx hp fp sp M Good P O Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaH pre hp fp sp)by(unfold YaH in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(YfY8(strlit "tx")_ _ _ _ _ Path ltac:(vm_compute;reflexivity));exact Tx).
assert(Gp:Ya pre(strlit "t")tag)by(unfold Ya;rewrite(YfY8(strlit "t")_ _ _ _ _ Path ltac:(vm_compute;reflexivity));exact Tg).
destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfY8 _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhmD _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0;unfold Ya in Nf0;rewrite Nf0 in G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf0).
{ destruct(decide(cnt=nf0))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf0))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf0))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf0.
pose proof(YfY7(strlit "k")_ _ _ _ _ Path 0 18446744073709551615 6 8 k_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
pose proof(w2n_lt hp)as Hfit.
assert(Dp:Yrp pre h(w2n cnt)lo hi)by(apply(descriptors_frame s pre h(w2n cnt)_ _ D ltac:(lia));intros a A1 A2;apply Kp;lia).
refine(YmuG tx h cnt lo hi hp fp sp tag pre Mp Hp _ Gp _ Nine Late).
- split;[exact Pp|split;[exact O|split;[exact Tp|split;[exact Arr|split;[exact Dp|repeat split;lia]]]]].
- intros kk Hk;pose proof(Kr kk Hk);lia.
Qed.
Definition YmuR:N:=100+(list_flat+YmuP).
Definition YmuS:N:=Eval vm_compute in match first_marked(fun p=>match p with Seq(panLang.Store _ _)(Seq(If _ _ _)q)=>YfK "lst" q|_=>false end)YPo with Some q=>YmuO(spine fields(YfK "lst")YmuR q)|None=>0 end.
Definition YmuT:N:=1000+YlOM.
Definition YmuU(p:prog 64):=match p with Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "rlp_decode_fully")|_=>false end.
Definition clear_flat:N:=Eval vm_compute in YmuO(spine fields YmuU(1+(YmuT+YmuS))YPo).
Definition YmuV:N:=Eval vm_compute in YmuO(spine fields(YfK "tx")(100+(84+clear_flat))YxM).
Example tags_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 sh3 g1 g2 er ea st3a st3b eg ega,YPo=Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1(Dec(strlit "t")sh2(panLang.Const(n2w 0))(Dec(strlit "nfields")sh3(panLang.Const(n2w 9)) (Seq(Yent g1 YmuK g2 er ea) (Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbDa)))))))) /\QaN.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true/\QaN.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true/\YA(Yent g1 YmuK g2 er ea)<=200/\YA(If g2(Yens(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea))<=200/\YA(Raise er ea)<=200/\floor_ok(Raise er ea)=true/\spine fields(YfK "lst")YmuR(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YbDa))=Some YmuS.
Proof. do 18 eexists;split;[reflexivity|repeat split;vm_compute;first[reflexivity|discriminate]]. Qed.
Lemma YmuW mk target(u:state 64 F)p s:caller_path mk target u p s ->mapped s ->decls_good small p=true ->Yth small s ->Yth small u.
Proof. intros Path M D G;exact(proj1(YcMy small Yenx p s target u(proj1 M)D G(cut_path_reaches _ _ _ _ _ Path))). Qed.
Lemma YmuX(s:state 64 F)p len:mapped s ->has_heap s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->locals s=FEMPTY|++list.ZIP([strlit "p";strlit "len"],[ValWord p;ValWord len]) ->w2n len<=YDE ->YlNl YFo YAk s(Yh guestFn_rlp_list_to_slices)list_flat.
Proof. refine(YlO0 panLang.Skip 0 1 0 0 YFo _ _ _ _ s p len);vm_compute;discriminate. Qed.
Lemma YmuY tx ta tm flag rem lo hi hp fp sp(s:state 64 F):mapped s ->has_heap s ->Yth small s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord ta;ValWord tm;ValWord rem]) ->lo<=w2n ta ->w2n ta+w2n tm<=hi ->hi<=w2n hp ->hi-lo<=YDE ->YmuL s ->once s YbDa YmuR.
Proof.
intros M H Good P O Tx T0 Top Lo Hi Hh Len Kinds.
change YbDa with(DecCall(strlit "lst")(Comb[One;One])(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]after_slices).
assert(Arg:forall vs,extra.OPT_MMAP(eval s)[RField 1(Var Local(strlit "top"));RField 2(Var Local(strlit "top"))]=Some vs ->vs=[ValWord ta;ValWord tm]).
{ intros vs A;cbn[extra.OPT_MMAP eval]in A;rewrite Top in A;cbn in A;injection A as<-;reflexivity. }
refine(YV3 _ _ _ _ _ _(YlNt YFo YAk(strlit "lst")_ _ _ _ list_flat YmuP s _ _ M H)_);[| |unfold YmuR;apply N.add_le_mono_r;vm_compute;discriminate].
- intros vs b ls rt A L;rewrite(Arg vs A)in L;rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ Qb3w.slices_lookup L)as(-> & -> &_).
lazymatch goal with|-YlNl _ _ ?st _ _=>refine(YmuX st ta tm M H _ _ eq_refl ltac:(lia))end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros vs b ls rt out mid A L Call Mm Hm;rewrite(Arg vs A)in L;rewrite(proj1 M)in L;destruct(entry_facts _ _ _ _ _ _ _ _ Qb3w.slices_lookup L)as(-> & -> &_).
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in Call end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycmi c mid _ fp sp ta tm out M P O Pc Lc ltac:(lia)Call)as(cnt& -> &D).
destruct(YbBo c mid _ fp sp _ M P O Call)as(cnt' &Eq&_&SliceRoom&P2&O2&_).
injection Eq as<-.
lazymatch goal with|-YKK _ _ ?st _ _=>set(second:=st)in*end.
refine(YmuQ tx hp cnt lo hi _ fp sp second Mm Hm _ P2 O2 _ T0 _ _ Hh SliceRoom Len _).
+unfold second;cbn[set_var set_locals locals];exact(YcMs small(locals s)(strlit "lst")_ Good eq_refl).
+unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx.
+unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+exact(Yenw second _ _ _ _ _ _ D Lo Hi).
+destruct Kinds as(tag&nf&K1&K2&K3);exists tag,nf;split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K1|split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K2|exact K3]].
Qed.
Lemma YmuZ a1 a2 st rm(s:state 64 F):mapped s ->has_heap s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->w2n st+w2n rm<dimword 64 ->w2n rm<=YDE ->once s(Yens a1 a2)(YA(Yens a1 a2)+YlOM).
Proof.
intros M H E1 E2 Fit Len;unfold Yens;apply YlOG;[|vm_compute;reflexivity|intros d h Bad;discriminate Bad|exact M|exact H].
intros vs b ls rt A L;cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as<-;rewrite(proj1 M)in L.
exact(YlOR YFo s st rm _ b ls rt M H eq_refl Fit Len L).
Qed.
Lemma Ymua src n g1 g2 er ea(s:state 64 F):mapped s ->has_heap s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->1<=w2n n ->w2n src+w2n n<dimword 64 ->w2n n<=YDE ->YA(Yent g1 YmuK g2 er ea)<=200 ->YA(If g2(Yens(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea))<=200 ->YA(Raise er ea)<=200 ->floor_ok(Raise er ea)=true ->once s(Yent g1 YmuK g2 er ea)YmuT.
Proof.
intros M H Ps Ls One_n Fit Len S1 S2 S3 Fl;unfold Yent in*.
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
assert(W1:w2n(src+n2w 1)%w=w2n src+1)by(rewrite Yq by lia;reflexivity).
assert(W2:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);reflexivity).
refine(YV3 _ _ _ _ _ _(YlOH YFo YAk _ _ _(400+YlOM)(500+YlOM)s _ _)_).
- intros w _ _;refine(YV3 _ _ _ _ _ _(seq_here YFo YAk _ YmuK _(YmuO(walk fields YmuK))s(YmuZ _ _ _ _ s M H E1 E2 ltac:(lia)ltac:(lia))_ M H)_).
+intros u _ Mu Hu;apply(walk_ok YFo YAk fields(YlOL YFo)YmuK);[vm_compute;reflexivity|exact Mu|exact Hu].
+assert(T:YmuO(walk fields YmuK)<=200)by(vm_compute;discriminate);assert(U:YA(Yens(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))<=100)by(vm_compute;discriminate);lia.
- intros _;refine(YV3 _ _ _ _ _ _(YlOH YFo YAk _ _ _(100+YlOM)200 s _ _)_).
+intros w _ _;refine(YV3 _ _ _ _ _ _(YmuZ(Var Local(strlit "p"))(Var Local(strlit "len"))src n s M H Ps Ls Fit Len)_).
assert(U:YA(Yens(Var Local(strlit "p"))(Var Local(strlit "len")))<=100)by(vm_compute;discriminate);lia.
+intros _;refine(YV3 _ _ _ _ _ _(leaf_here YFo YAk(Raise er ea)s eq_refl Fl M H)S3).
+lia.
- unfold YmuT;lia.
Qed.
Theorem Ymub src n tx hp fp sp(s:state 64 F):mapped s ->has_heap s ->Yth small s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->1<=w2n n ->w2n n<=YDE ->w2n src+w2n n<=w2n tx ->w2n tx+400<=w2n hp ->once s YPo clear_flat.
Proof.
intros M H Good P O Tx Ps Ls Pos Len Low T0;pose proof(w2n_lt hp)as Hfit.
destruct tags_shape as(mr&ma&s1a&s1b&s2a&s2b&e1&sh1&sh2&sh3&g1&g2&er&ea&st3a&st3b&eg&ega&Sh&Fp&Fl&S1&S2&S3&Fr&Rs).
refine(spine_ok YFo YAk fields(YlOL YFo)YmuU(1+(YmuT+YmuS))YPo clear_flat s _ M H _);[vm_compute;reflexivity|].
intros target x PathX Mx Hx.
pose proof PathX as Q;rewrite Sh in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u1&Mz&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(u2&St1&Q2).
destruct(path_seq _ _ _ _ _ _ Q2 eq_refl)as(u3&St2&Q3).
destruct(path_dec _ _ _ _ _ _ _ _ Q3 eq_refl)as(v1&_&Q4).
destruct(path_dec _ _ _ _ _ _ _ _ Q4 eq_refl)as(v2&V2&Q5).
destruct(path_dec _ _ _ _ _ _ _ _ Q5 eq_refl)as(v3&V3&Q6).
cbn[eval]in V2,V3;injection V2 as<-;injection V3 as<-.
pose proof(YmuH _ _ _ _ _ _ Q6 eq_refl)as Tg;subst target.
pose proof(YUE _ _ _ _ Q6 eq_refl)as Ex.
destruct(Ybr _ _ _ _ St1)as(K1&_);destruct(Ybr _ _ _ _ St2)as(K2&_).
assert(Px:Ya x(strlit "p")src).
{ rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;change(FLOOKUP(locals u1)(strlit "p")=Some(ValWord src));rewrite(QaN.Ybg _ _ Fp _ _ _ Mz Logic.I);exact Ps. }
assert(Lx:Ya x(strlit "len")n).
{ rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;change(FLOOKUP(locals u1)(strlit "len")=Some(ValWord n));rewrite(QaN.Ybg _ _ Fl _ _ _ Mz Logic.I);exact Ls. }
assert(Tx0:Ya x(strlit "t")(n2w 0))by(rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Nx:Ya x(strlit "nfields")(n2w 9))by(rewrite Ex;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
clear Ex Q Q1 Q2 Q3 Q4 Q5 Q6.
apply seq_here;[exact(Ymua src n g1 g2 er ea x Mx Hx Px Lx Pos ltac:(lia)Len S1 S2 S3 Fr)| |exact Mx|exact Hx].
intros y Disp My Hy.
destruct(Yenv x y src n g1 YmuK g2 er ea Mx Px Lx ltac:(vm_compute;reflexivity)Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Kinds:YmuL y).
{ pose proof Disp as D0;unfold Yent in D0;rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(eval x g1)as[[[w]|fs|nm fs]|];try discriminate D0;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya5 _ _ _ _ D0)as(u&C&R);refine(YmuN u y(n2w 9)_ ltac:(vm_compute;discriminate)R).
unfold Ya;rewrite(QaN.Ybg(strlit "nfields")(Yens _ _)eq_refl _ _ _ C Logic.I);exact Nx.
- rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(eval x g2)as[[[w2]|fs|nm fs]|];try discriminate D0;destruct(negb(bool_decide(w2=n2w 0))).
+exists(n2w 0),(n2w 9);split;[unfold Ya;rewrite(QaN.Ybg(strlit "t")(Yens _ _)eq_refl _ _ _ D0 Logic.I);exact Tx0|split;[unfold Ya;rewrite(QaN.Ybg(strlit "nfields")(Yens _ _)eq_refl _ _ _ D0 Logic.I);exact Nx|split;[vm_compute;discriminate|]]].
intros[Bad|Bad];apply(f_equal w2n)in Bad;vm_compute in Bad;discriminate Bad.
+rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0.
destruct(FLOOKUP(eshapes x)er),(eval x ea);try discriminate D0;destruct(_&&_)%bool in D0;discriminate D0. }
refine(spine_ok YFo YAk fields(YlOL YFo)(YfK "lst")YmuR _ YmuS y Rs My Hy _).
intros target b PathB Mb Hb;pose proof(YmuH _ _ _ _ _ _ PathB eq_refl)as Tg;subst target.
assert(Path2:caller_path(YfK "lst")YbDa b YPo s).
{ refine(YmuI YmuU(YfK "lst")_ _ x b YPo s PathX ltac:(vm_compute;reflexivity)_).
exact(Yxi _ _ _ _ _ _ _ eq_refl Disp PathB). }
destruct(path_seq _ _ _ _ _ _ PathB eq_refl)as(y2&St3&Q8).
destruct(path_seq _ _ _ _ _ _ Q8 eq_refl)as(y3&Gd&Q9).
pose proof(YUE _ _ _ _ Q9 slices_marked)as Eb;pose proof(guard_skip _ _ _ _ _ Gd)as E3;rewrite E3 in Eb.
destruct(Ybr _ _ _ _ St3)as(K3&_).
assert(Lb:locals b=locals y)by(rewrite Eb;exact K3).
destruct decoder_prefix_checks as(_&Second&_&Heap2&_).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path2 Second M(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P O)))))as(h&f&sp' &Pb&Ob).
pose proof(YbDb _ _ _ _ _ Path2(proj1 M)Heap2)as H1.
assert(Hh:h=hp).
{ pose proof(proj1 Pb)as G;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in G;rewrite H1 in G;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in G;rewrite(proj1 P)in G;injection G;auto. }
subst h.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yq by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAq st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
refine(YmuY tx ta tm flag rm(w2n src)(w2n src+w2n n)hp f sp' b Mb Hb _ Pb Ob _ T0 _ ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)_).
- exact(YmuW _ _ _ _ _ Path2 M ltac:(vm_compute;reflexivity)Good).
- unfold Ya;rewrite(YfY8(strlit "tx")_ _ _ _ _ Path2 ltac:(vm_compute;reflexivity));exact Tx.
- rewrite Lb;exact Ty.
- destruct Kinds as(tag&nf&A1&A2&A3);exists tag,nf;unfold Ya in*;rewrite Lb;auto.
Qed.
Theorem Ymuc src n hp0 fp0 sp0(s:state 64 F):mapped s ->has_heap s ->Yth small s ->YaH s hp0 fp0 sp0 ->YbD hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->w2n n<=YDE ->once s YxM YmuV.
Proof.
intros M H Good P0 O0 Ps Ls Room Len.
refine(spine_ok YFo YAk fields(YlOL YFo)(YfK "tx")(100+(84+clear_flat))YxM YmuV s _ M H _);[vm_compute;reflexivity|].
intros target a Path1 Ma Ha.
assert(Pos:1<=w2n n).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof Path1 as Q;rewrite Sh in Q.
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(u&G&_);pose proof(YhmD _ _ _ _ _ G)as G0.
destruct(N.eq_dec(w2n n)0)as[Z|];[|lia];exfalso;assert(n=n2w 0)as->by(rewrite<-(n2w_w2n n),Z;reflexivity).
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite(proj2(bool_decide_spec _)eq_refl)in G0;injection G0 as G0;vm_compute in G0;discriminate G0. }
pose proof(YmuH _ _ _ _ _ _ Path1 tx_alloc_path)as Tg;subst target.
destruct decoder_prefix_checks as(First&_).
destruct(YbDB _ _ _ _ _ _(@YbDW F)Path1 First M(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P0 O0)))))as(tx&fp&sp&P&O).
pose proof(YbDb _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as G;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in G;rewrite H0 in G;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in G;rewrite(proj1 P0)in G;injection G;auto. }
subst tx.
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(YfY8(strlit "p")_ _ _ _ _ Path1 ltac:(vm_compute;reflexivity));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(YfY8(strlit "len")_ _ _ _ _ Path1 ltac:(vm_compute;reflexivity));exact Ls).
pose proof(YmuW _ _ _ _ _ Path1 M ltac:(vm_compute;reflexivity)Good)as Ga.
refine(YV3 _ _ _ _ _ _(YlNu YFo YAk(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YPo 84 clear_flat a YlO1 _ _ Ma Ha)_);[vm_compute;reflexivity| |apply N.add_le_mono_r;vm_compute;discriminate].
intros vs pc ls rt v allocated Args L Alloc Mz Hz;cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAE _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch goal with|-YKK _ _ ?st _ _=>set(first:=st)in*end.
change(w2n(n2w 400:word 64))with 400 in RoomT.
refine(Ymub src n hp0 _ fp sp first Mz Hz _ P1 O1 _ _ _ Pos Len Room RoomT).
- unfold first;cbn[set_var set_locals locals];exact(YcMs small(locals a)(strlit "tx")_ Ga eq_refl).
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa.
- unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La.
Qed.
End Decoder.
End QewI.
Module QewJ.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qdo ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z Qar Qao Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW8 QdZA Qdat.
Import QdfS QCE Qdar QdfW Qesj Qb3x Qs9 QaQ QewH QdfV Q0m QaM QewI QaVK QcGo QaTx Qan Qa4x QaXk QdJq Qdtr QdQp Qvu QaN Qhu QaFF Qjy QdJu QdW9 Qcz Qcg QdfQ QdfR.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Wrapper.
Context {F:Type}.
Variables C Extra:N.
Lemma Ymud key tag ev er ea f args a(s:state 64 F): (forall vs body ls rt,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->YlNl C Extra(set_locals ls(dec_clock s))body a) ->mapped s ->has_heap s ->let p:=panLang.Call(Some(Some(Local,key),Some(tag,(ev,Raise er ea))))f args in YKK C Extra s p(YA p+(a+YA(Raise er ea))).
Proof.
intros P M H p r t k E good W;unfold p in*.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as<-;injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
pose proof(P vs body ls rt eq_refl L)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev0]|];cbn beta iota in W,E;cbn[owed resumes spare spared]in X;try solve[injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
- cbn[Yn4 Yix]in W;injection W as<-.
destruct(negb _)in E;[injection E as<- <-;split;[cbn[owed resumes spare spared];lia|discriminate]|].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|split;[cbn[owed resumes spare spared];lia|discriminate]].
destruct(Y eq_refl)as(low&Al);split;[lazymatch goal with|- ?l+owed _ _ _<= ?rhs=>change(l+C*room z<=rhs)end;cbn[spare];nia|intros _;exists low;exact Al].
- assert(Hz:has_heap z)by(exact(Y eq_refl)).
assert(Lv:forall w:state 64 F,room w=room z ->has_heap w ->forall r0 t0 k0,evaluate(Raise er ea,w)=(r0,t0) ->source_work YA(Raise er ea)w=Some k0 ->k0=YA(Raise er ea) /\spare Extra r0=Extra/\owed C r0 t0<=C*room z/\(resumes r0=true ->has_heap t0)).
{ intros w Rw Hw r0 t0 k0 E0 W0;rewrite YaO in W0;cbn[work_layer]in W0;injection W0 as<-;split;[apply N.add_0_r|].
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0.
destruct(FLOOKUP(eshapes w)er),(eval w ea);try(injection E0 as<- <-;split;[reflexivity|split;[cbn[owed resumes];lia|discriminate]]).
destruct(_&&_)%bool in E0;injection E0 as<- <-;(split;[reflexivity|split;[cbn[owed resumes];try change(room(empty_locals w))with(room w);rewrite ?Rw;lia|try discriminate;intros _;exact Hw]]). }
destruct(bool_decide(eid=tag))eqn:Tag.
+destruct(FLOOKUP(eshapes s)eid)as[sh|]eqn:Es;[|cbn[Yn4 Yix]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
destruct(_&&_)%bool in W,E;[|cbn[Yn4 Yix]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];nia|discriminate]].
rewrite<-?YaO in W.
lazymatch type of E with evaluate(_,?w)=_=>destruct(Yaz YA(Raise er ea)w)as[h Hh];rewrite Hh in W;destruct(Lv w eq_refl Hz _ _ _ E Hh)as(-> &Sp&Ow&Hv)end.
cbn[Yn4 Yix]in W;injection W as<-;split;[rewrite Sp;nia|exact Hv].
+cbn[Yn4 Yix]in W;injection W as<-;injection E as<- <-;split;[cbn[owed resumes spare spared];change(room(empty_locals z))with(room z);nia|intros _;exact Hz].
Qed.
End Wrapper.
Section Rounds.
Context {F:Type}.
Local Abbreviation once:=(YKK YFo YAk).
Definition Ymue:N:=Eval vm_compute in 100+YmuV.
Lemma Ymuf src n hp fp sp vs b ls rt(s:state 64 F):mapped s ->YaH s hp fp sp ->YbD hp fp sp ->vs=[ValWord src;ValWord n] ->w2n src+w2n n<=w2n hp ->w2n n<=YDE ->lookup_code Yi(strlit "decode_transaction")vs=Some(b,(ls,rt)) ->b=Yh guestFn_decode_transaction/\YlNl YFo YAk(set_locals ls(dec_clock s))b Ymue.
Proof.
intros M P O ->Fit Len L;destruct(entry_facts _ _ _ _ _ _ _ _ transaction_decl L)as(-> &Els&_);split;[reflexivity|].
assert(H:has_heap s)by(exists(w2n hp),hp;split;[exact(proj1 P)|split;[lia|exact(proj1(proj2 O))]]).
lazymatch goal with|-YlNl _ _ ?st _ _=>set(en:=st)end.
assert(Pe:Ya en(strlit "p")src)by(unfold en,Ya;rewrite Els;reflexivity).
assert(Le:Ya en(strlit "len")n)by(unfold en,Ya;rewrite Els;reflexivity).
assert(Me:mapped en)by exact M;assert(He:has_heap en)by exact H;assert(Ae:YaH en hp fp sp)by exact P.
clearbody en;apply YlNn;unfold Yh,guestFn_decode_transaction;cbn[body].
refine(YV3 _ _ _ _ _ _(YlNs _ _ _ _ _ _ _ en _ Me He)_);[|shelve].
intros v0 V0;cbn[eval]in V0;injection V0 as<-.
apply YlNs;[|exact Me|exact He];intros v1 V1;cbn[eval]in V1;injection V1 as<-.
apply seq_here;[| |exact Me|exact He].
- apply Ymud with(a:=YmuV);[|exact Me|exact He].
intros vs b ls0 rt0 A L0;cbn[extra.OPT_MMAP eval set_var set_locals locals]in A;rewrite !FLOOKUP_UPDATE in A;cbn in A;unfold Ya in Pe,Le;rewrite Pe,Le in A;injection A as<-.
change(lookup_code(code en)(strlit "decode_transaction_rlp")[ValWord src;ValWord n]=Some(b,(ls0,rt0)))in L0;rewrite(proj1 Me)in L0.
destruct(entry_facts _ _ _ _ _ _ _ _ transaction_rlp_decl L0)as(-> &E0&_);apply YlNn.
lazymatch goal with|-YKK _ _ ?st _ _=>refine(Ymuc src n hp fp sp st Me He _ Ae O _ _ Fit Len)end.
+unfold Yth;cbn[set_locals locals];rewrite E0;exact(YcMs small _(strlit "len")_(YcMs small _(strlit "p")_(YcMr small)eq_refl)eq_refl).
+unfold Ya;cbn[set_locals locals];rewrite E0;reflexivity.
+unfold Ya;cbn[set_locals locals];rewrite E0;reflexivity.
- intros u _ Mu Hu;lazymatch goal with|-YKK _ _ _ ?p _=>exact(leaf_here YFo YAk p u eq_refl eq_refl Mu Hu)end.
Unshelve. vm_compute;discriminate.
Qed.
Definition Ymug:=match versioned_round with DecCall _ _ _ l _=>l|_=>[]end.
Definition Ymuh:=match versioned_round with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Ymui:versioned_round=DecCall(strlit "tx")One(strlit "decode_transaction")Ymug Ymuh.
Proof. vm_compute;reflexivity. Qed.
Definition tail_flat:N:=Eval vm_compute in known(loop_quote 0[]scan_known Ymuh).
Lemma tail_quote:loop_quote 0[]scan_known Ymuh=Some tail_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_once(s:state 64 F):mapped s ->has_heap s ->once s Ymuh tail_flat.
Proof.
intros M H;apply YlNo;[vm_compute;reflexivity|exact M|exact H|];intros r t k E Nt W.
assert(Q:Ybt 0 Ymuh s Yl8o scan_known).
{ apply Yri;[vm_compute;reflexivity|];apply Ydr;pose proof(Yl8w F)as K;change scan_price with scan_known in K;exact K. }
pose proof(loop_quote_ok Ymuh s 0[]scan_known Ymuh tail_flat Yl8o(no_rate _ _ _) (or_introl eq_refl)Q tail_quote)as P.
pose proof(YkUs _ _ _ _ _ P s r t k(reached_root _ _)M H E Nt W);lia.
Qed.
Definition Ymuj arr n pl(s:state 64 F):=exists hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\w2n arr+16*n<=w2n hp/\w2n pl<=w2n hp/\ YciR s arr n pl/\Ya s(strlit "txs")arr/\Ya s(strlit "ntx")(n2w n) /\ exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma Ymuk(s:state 64 F)arr n j pl vs:Ya s(strlit "txs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->YciR s arr n pl ->extra.OPT_MMAP(eval s)Ymug=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n YG<=w2n p/\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&Lo&Range);unfold Ya in Arr,I.
set(a1:=(Op asm.Add[Var Local(strlit "txs");Panop panLang.Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]:panLang.exp 64)).
set(a2:=(Op asm.Add[Var Local(strlit "txs");Panop panLang.Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:panLang.exp 64)).
assert(Pa:eval s a1=Some(ValWord(arr+n2w(16*j))%w)).
{ cbn[a1 eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w(16*j))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s a2=Some(ValWord(Ynm arr j))).
{ cbn[a2 eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Ynm arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Ynm;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One a1;panLang.Load One a2]=Some vs)in Args;clearbody a1 a2.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One a1))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One a2))as[b|]eqn:B;[|discriminate].
pose proof(Ycgf s _ _ _ _ Pa P A)as ->;pose proof(Ycgf s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
Definition round_flat:N:=Eval vm_compute in 100+(Ymue+tail_flat).
Lemma Ymul(s:state 64 F)j n v:n<1073741824 ->Ya s(strlit "ntx")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->j<n.
Proof.
intros Bn N0 I Le G Nz.
assert(Sm:forall x,x<=n ->w2n(n2w x:word 64)=x)by(intros x X;change(w2n(n2w x:word 64))with(x mod dimword 64);change(dimword 64)with 18446744073709551616;apply N.mod_small;lia).
pose proof(Ybsa s _ _ _ _ v I N0 ltac:(rewrite Sm by lia;change(INT_MIN 64)with 9223372036854775808;lia)ltac:(rewrite Sm by lia;change(INT_MIN 64)with 9223372036854775808;lia)G Nz)as Lt.
rewrite !Sm in Lt by lia;exact Lt.
Qed.
Lemma Ymum(hp fp sp pl p len:word 64):YbD hp fp sp ->w2n pl<=w2n hp ->w2n YG<=w2n p ->w2n p+w2n len+8<=w2n pl ->w2n p+w2n len<=w2n hp/\w2n len<=YDE.
Proof. intros O A B C;pose proof(proj1(proj2 O))as Hi;change(w2n hp<=2952790016)in Hi;change(2701132496<=w2n p)in B;unfold YDE;lia. Qed.
Lemma Ymun arr n pl(s:state 64 F)v:n<1073741824 ->Ymuj arr n pl s ->mapped s ->has_heap s ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->once(dec_clock s)versioned_round round_flat.
Proof.
intros Bn(hp&fp&sp&P&O&Ea&Ep&Rows&Tx&Nx&j&Le&I)M H G Nz;pose proof(Ymul s j n v Bn Nx I Le G Nz)as J;rewrite Ymui.
refine(YV3 _ _ _ _ _ _(YlNt YFo YAk _ _ _ _ _ Ymue tail_flat(dec_clock s)_ _ M H)_);[| |vm_compute;discriminate].
- intros vs b ls rt A L;destruct(Ymuk(dec_clock s)arr n j pl vs Tx I J Rows A)as(p&len& -> &Lo&R).
destruct(Ymum _ _ _ _ _ _ O Ep Lo R)as(Fit&Len);change(code(dec_clock s))with(code s)in L;rewrite(proj1 M)in L.
exact(proj2(Ymuf p len hp fp sp _ b ls rt(dec_clock s)M P O eq_refl Fit Len L)).
- intros vs b ls rt w z _ _ _ Mz Hz;apply tail_once;[exact Mz|exact Hz].
Qed.
Lemma Ymuo arr n pl(s:state 64 F)v r u:n<1073741824 ->Ymuj arr n pl s ->mapped s ->eval s versioned_test=Some(ValWord v) ->v<>n2w 0 ->evaluate(versioned_round,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->Ymuj arr n pl u.
Proof.
intros Bn(hp&fp&sp&P&O&Ea&Ep&Rows&Tx&Nx&j&Le&I)M G Nz E R;pose proof(Ymul s j n v Bn Nx I Le G Nz)as J.
assert(Iu:Ya u(strlit "i")(n2w(j+1))).
{ pose proof(YhI(strlit "i")versioned_round 1 ltac:(vm_compute;reflexivity)(dec_clock s)(n2w j)I)as St;rewrite E in St;rewrite word_add_n2w in St;destruct R as[->| ->];cbn[Ywl]in St;first[exact St|contradiction|discriminate St|idtac "ST"]. }
assert(Ms:mapped(dec_clock s))by exact M;change(YaH(dec_clock s)hp fp sp)in P;change(YciR(dec_clock s)arr n pl)in Rows.
change(Ya(dec_clock s)(strlit "txs")arr)in Tx;change(Ya(dec_clock s)(strlit "ntx")(n2w n))in Nx;clear I Le G M;revert P Rows Tx Nx E Ms;generalize(dec_clock s);clear s;intros s P Rows Tx Nx E M.
assert(Tu:Ya u(strlit "txs")arr)by(unfold Ya;rewrite(Ybg(strlit "txs")versioned_round ltac:(vm_compute;reflexivity)_ _ _ E ltac:(destruct R as[->| ->];exact Logic.I));exact Tx).
assert(Nu:Ya u(strlit "ntx")(n2w n))by(unfold Ya;rewrite(Ybg(strlit "ntx")versioned_round ltac:(vm_compute;reflexivity)_ _ _ E ltac:(destruct R as[->| ->];exact Logic.I));exact Nx).
rewrite Ymui in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|destruct R as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct R as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct R as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[q|]z]eqn:B;[destruct q|];try solve[destruct R as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct R as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>set(first:=st)in E;destruct(evaluate(q,first))as[r1 last]eqn:Body end.
injection E as -> <-.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)transaction_decl L)as ->.
pose proof(YI _(set_locals ls(dec_clock s))_ _ B M)as Mz.
destruct(YhnY(set_locals ls(dec_clock s))z arr n pl hp fp sp _ M P O Ea Rows B)as(Rz&next&Pz&Oz&Grow).
pose proof(YgH YcqY YcqZ Ymuh ltac:(vm_compute;reflexivity)first last r(proj1 Mz)Body)as Same.
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory last=memory z)in Mem;change(globals last=globals z)in Gl.
exists next,fp,sp;split;[unfold YaH;change(globals(set_locals _ last))with(globals last);rewrite Gl;exact Pz|split;[exact Oz|split;[lia|split;[lia|split;[|split;[exact Tu|split;[exact Nu|exists(j+1);split;[lia|exact Iu]]]]]]]].
unfold YciR;change(memory(set_locals _ last))with(memory last);rewrite Mem;exact Rz.
Qed.
Definition Ymup:N:=Eval vm_compute in(YA(While versioned_test versioned_round)+round_flat)/400+1.
Definition loop_flat:N:=Eval vm_compute in 2*YA(While versioned_test versioned_round)+round_flat.
Definition scan_rate:N:=Eval vm_compute in YFo+Ymup.
Theorem Ymuq arr n pl(s:state 64 F):n<1073741824 ->Ymuj arr n pl s ->mapped s ->has_heap s ->YKK scan_rate YAk s(While versioned_test versioned_round)loop_flat.
Proof.
intros Bn Sp M H;assert(Fl:floor_ok versioned_round=true)by(vm_compute;reflexivity).
pose proof(YlNp YFo YAk Ymup 400 versioned_test versioned_round round_flat(Ymuj arr n pl)Fl ltac:(lia)ltac:(vm_compute;discriminate))as K.
change scan_rate with(YFo+Ymup);change loop_flat with(2*YA(While versioned_test versioned_round)+round_flat).
intros r t k E Nt W;refine(K _ _ s Sp M H r t k E Nt W).
- intros x v Sx Mx Hx G Nz;exact(Ymun arr n pl x v Bn Sx Mx Hx G Nz).
- intros x v r0 u Sx Mx Hx G Nz E0 R;split;[|exact(Ymuo arr n pl x v r0 u Bn Sx Mx G Nz E0 R)].
destruct(YdS versioned_round(dec_clock x)u r0 Fl Mx Hx E0 ltac:(destruct R as[->| ->];reflexivity))as(_&Hu).
exact(grows_room x u Hx Hu(YkyL(dec_clock x)u r0 R(proj1 Mx)E0)).
Qed.
Lemma field_load(s:state 64 F)x(a w e:word 64)v:Ya s x a ->memory s(a+e)%w=Word w ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const e]))=Some v ->v=ValWord w.
Proof.
intros X M E;refine(Ycgf s _ _ _ _ _ M E);cbn[eval extra.OPT_MMAP];unfold Ya in X;rewrite X;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Ymur:=match YAb with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q)))))))=>q|_=>panLang.Skip end.
Definition Ymus:N:=Eval vm_compute in 200+loop_flat.
Theorem Ymut si pl hdr hp fp sp(s:state 64 F):mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n hdr<=w2n hp ->Ya s(strlit "si")si ->memory s si=Word pl ->YMY s pl hdr ->YKK scan_rate YAk s YAb Ymus.
Proof.
intros M P O Low Si Obj(Room&arr&n&Arr&Num&Bn&_&Size&Rows).
assert(H:has_heap s)by(exists(w2n hp),hp;split;[exact(proj1 P)|split;[lia|exact(proj1(proj2 O))]]).
assert(Obj0:memory s(si+n2w 0)%w=Word pl)by(rewrite(proj1 WORD_ADD_0);exact Obj).
unfold YAb,Yh,guestFn_is_valid_versioned_hashes;cbn[body].
refine(YV3 _ _ _ _ _ _(YlNs _ _ _ _ _ _ _ s _ M H)_);[|shelve];intros v1 V1;pose proof(field_load s _ _ _ _ _ Si Obj0 V1)as ->;clear V1.
apply YlNs;[|exact M|exact H];intros v2 V2.
lazymatch type of V2 with eval ?st _=_=>pose proof(field_load st(strlit "pl")pl arr(n2w 32)v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Arr V2)as ->end;clear V2.
apply YlNs;[|exact M|exact H];intros v3 V3.
lazymatch type of V3 with eval ?st _=_=>pose proof(field_load st(strlit "pl")pl(n2w n)(n2w 40)v3 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Num V3)as ->end;clear V3.
apply YlNs;[|exact M|exact H];intros v4 _.
apply YlNs;[|exact M|exact H];intros v5 _.
apply YlNs;[|exact M|exact H];intros v6 _.
apply YlNs;[|exact M|exact H];intros v7 V7;cbn[eval]in V7;injection V7 as<-.
apply seq_here;[| |exact M|exact H].
- lazymatch goal with|-YKK _ _ ?st _ _=>refine(Ymuq arr n pl st Bn _ M H)end.
exists hp,fp,sp;split;[exact P|split;[exact O|split;[lia|split;[lia|split;[exact Rows|]]]]].
split;[|split;[|exists 0;split;[lia|]]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros u _ Mu Hu;exact(walk_ok scan_rate YAk fields(YlOL scan_rate)Ymur _ u ltac:(vm_compute;reflexivity)Mu Hu).
Unshelve. vm_compute;discriminate.
Qed.
End Rounds.
End QewJ.
Module QewK.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7.
Import Qa0Z Qay QbM QeQ QaP Qds QdXz QdZ4 QdZ6 Qdar Qdas Qdag QdfN.
Import FrameIterationWork(YMn).
Import MappedSelectedCopy(normal_bind_grades).
Import QdW8 QdZA Qdat.
Import QdfS QCE Qdar QdfW Qs9 QaQ QdfV Q0m QaM Qa4x Qdtr Qvu Qjy QdW9 Qcg QdfQ QewJ Qb28 Q71 QNL QJ Qfl Qcn QcR.
Import QdWV Qcy Qaw Qcn Qb6 Qai Qcg QdfQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition Ymuu(p:prog 64):bool:=Qdau.hashes_mark p.
Example versioned_once:YcFE Ymuu(strlit "is_valid_versioned_hashes")YsF/\Ymuu YAb=true.
Proof. Local Transparent Yi guestAst. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Example vvh_shape:YsF=DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes")[Var Local(strlit "si")]Ycqe.
Proof. vm_compute;reflexivity. Qed.
Lemma Ymuv:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(YAb,One)).
Proof. Local Transparent Yi guestAst. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem Ymuw input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->mapped start ->reached QG.entry_call start YAb u ->YKK scan_rate YAk u YAb Ymus.
Proof.
intros D start Un Sv M At;destruct versioned_once as(Once&Mk).
destruct(YcFF _ _ _ _ start u Once Mk(proj1 M)At)as(b&args&ls&rt&Rb&Call& (vs&Args&Look&_) & ->).
rewrite vvh_shape in Call;destruct Call as(_&Eargs);subst args.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
destruct(YeiE input ctxt s0 k b 0 D Un Sv(N.le_0_l _)Rb)as((hp&fp&sp&Ptr&Order) &si&pl&hdr&_&Si&_&_&Obj& (floor&Hp&Low&_) &Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Si;rewrite Si in Args;injection Args as<-.
rewrite(proj1 Mb)in Look;destruct(entry_facts _ _ _ _ _ _ _ _ Ymuv Look)as(_&Els&_).
refine(Ymut si pl hdr hp fp sp(set_locals ls(dec_clock b))Mb Ptr Order Low _ Obj Rows).
unfold Ya;cbn[set_locals locals];rewrite Els;reflexivity.
Qed.
  Definition Ymux:N:=Eval vm_compute in Ymus+YAk.
Theorem Ymuy input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->mapped start ->reached QG.entry_call start YAb u ->YdR scan_rate u YAb Ymux.
Proof.
intros D start Un Sv M At r t j E Nt W;destruct(Ymuw input ctxt s0 k u D Un Sv M At r t j E Nt W)as(Le&G);split;[|exact G].
assert(spare YAk r<=YAk)by(destruct r as[[]|];cbn[spare];lia);change Ymux with(Ymus+YAk);lia.
Qed.
Definition length_price:N:=Eval vm_compute in Ymus+YAk+scan_rate*251658241.
Theorem Ymuz:YjL YAb length_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdau.hashes_heap _ u M B U P At)as[Heap Cap].
destruct(Ymuw input ctxt s0 k u D U P M At r z j E Nt W)as(Le&_).
pose proof(N.mul_le_mono_l _ _ scan_rate Cap);assert(spare YAk r<=YAk)by(destruct r as[[]|];cbn[spare];lia).
change length_price with(Ymus+YAk+scan_rate*251658241);lia.
Qed.
End QewK.
Module QewL.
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
Import QaP QeQ Qay QbM QT QN QQ.
Import Parameters.
Import QhC QJP Qdo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb.
Definition Ymv0(fn:decl 64):=snd(List.nth 0(Qdsb.loops(Yh fn)) (Const(n2w 0),Skip)).
Definition Ymv1:=Ymv0 guestFn_ssz_check_offsets.
Definition split_row:=Ymv0 guestFn_ssz_split_var_list.
Definition Ymv2:=Ymv0 guestFn_decode_bytes_list.
Definition Ymv3:=Ymv0 guestFn_decode_requests.
Definition Ymv4:=Ymv0 guestFn_decode_stateless_input.
Definition reading {F}(p:prog 64)byte a:=forall(s t:state 64 F)r,evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->exists v,eval s(Ya7H byte a)=Some v.
Lemma Ymv5 F x sh a es tail: @reading F(Dec x sh(Op Or(LoadByte a::es))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma Ymv6 F dst a es tail: @reading F(Seq(Store dst(Op Or(LoadByte a::es)))tail)true a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body].
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s dst)as[[[w]|fs|nm fs]|];try solve[intros E[->| ->];discriminate].
destruct(eval s(Op _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(LoadByte a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval extra.OPT_MMAP]in V;cbn[eval]in Z;rewrite Z in V;discriminate.
Qed.
Lemma Ymv7 {F} p base d byte: @reading F p byte(indexed_address base(strlit "i")d)->nested_stride base p=Some 0->nested_stride(strlit "i")p=Some 1->0<d<=64->forall(s t:state 64 F)r,mapped s->evaluate(p,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YleJ t(indexed_address base(strlit "i")d)<YleJ s(indexed_address base(strlit "i")d).
Proof.
intros Read Base Step D s t r M E A.
destruct(Read s t r E A)as(v&V).
destruct(Ya7I _ _ s _(proj2 M)V)as(w&W&_&H).
refine(YleK s t _ _ d W _ H D).
destruct(Ya7G _ _ _ _ _ W)as(b&i&B&I&J);injection J as ->.
pose proof(YhI _ _ _ Base s b B)as B'.
pose proof(YhI _ _ _ Step s i I)as I'.
rewrite E in B',I';destruct A as[->| ->];[|contradiction].
rewrite(proj1 WORD_ADD_0)in B';rewrite(Yvy _ _ _ _ _ d B' I'),Ya9f,N.mul_1_l;reflexivity.
Qed.
Lemma Ymv8 F:@reading F Ymv1 false(indexed_address(strlit "offs")(strlit "i")8).
Proof. intros s t r;apply Ya9e;reflexivity. Qed.
Lemma Ymv9 F:@reading F split_row true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold split_row,Ymv0;cbn[Yh body guestFn_ssz_split_var_list loops List.nth snd app];apply Ymv5. Qed.
Lemma YmvA F:@reading F Ymv3 true(indexed_address(strlit "p")(strlit "i")4).
Proof. unfold Ymv3,Ymv0;cbn[Yh body guestFn_decode_requests loops List.nth snd app];apply Ymv6. Qed.
Lemma YmvB F:@reading F Ymv4 true(indexed_address(strlit "wp")(strlit "i")4).
Proof. unfold Ymv4,Ymv0;cbn[Yh body guestFn_decode_stateless_input loops List.nth snd app];apply Ymv6. Qed.
End QewL.
Module QewM.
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
Import QaP QeQ QU Qay QbM QT QN QQ.
Import Parameters.
Import QhC Qdo.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb.
Import QewL QaN.
Definition YmvC:exp 64:=RField 0(Var Local(strlit "r")).
Definition YmvD:exp 64:=Op Add[YmvC;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YmvE F x a yes no tail: @reading F(Seq(If(Cmp Lower x(panLang.Load One a))yes no)tail)false a.
Proof.
intros s t r;rewrite evaluate_eqn;cbn[evaluate_body];rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp _ _ _))as[v|]eqn:V;[|intros E[->| ->];discriminate].
intros _ _;destruct(eval s(panLang.Load One a))as[z|]eqn:Z;[exists z;exact Z|].
cbn[eval]in V,Z;rewrite Z in V;destruct(eval s x)as[[[w]|fs|nm fs]|];discriminate.
Qed.
Lemma YmvF F:@reading F Ymv2 false YmvD.
Proof. unfold Ymv2,Ymv0;cbn[Yh body guestFn_decode_bytes_list loops List.nth snd app];apply YmvE. Qed.
Definition addr e:exp 64:=Op Add[e;Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)].
Lemma YmvG {F} (s t:state 64 F)e w:eval s(addr e)=Some(ValWord w)->eval t e=eval s e->evaluate(Ymv2,s)=(None,t)->eval t(addr e)=Some(ValWord(w+n2w 16)%w).
Proof.
intros A B E;unfold addr in*;cbn[eval extra.OPT_MMAP]in A|-*;rewrite B.
destruct(eval s e)as[[[p]|fs|nm fs]|]eqn:P;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]|fs1|nm1 fs1]|]eqn:I;try discriminate A.
pose proof(YhI(strlit "i")Ymv2 1 eq_refl s i I)as I'.
rewrite E in I';unfold Ya in I';rewrite I';injection A as<-.
change(Some(ValWord(p+(((i+n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((p+((i*n2w 16)+(n2w 8+n2w 0)))+n2w 16)%w)).
f_equal;unfold ValWord;f_equal;f_equal;stack_removeProof.wring.
Qed.
Import Qd0.
Lemma YmvH {F}(s t:state 64 F)r:mapped s->evaluate(Ymv2,s)=(r,t)->(r=None \/r=Some panSem.Continue)->YleJ t YmvD<YleJ s YmvD.
Proof.
intros M E Active;destruct(YmvF F s t r E Active)as(v&V).
destruct(Ya7I _ _ s _(proj2 M)V)as(w&A&_&H).
refine(YleK s t YmvD w 16 A _ H ltac:(lia)).
pose proof(YfU Ymv2 eq_refl _ _ _ E)as Exit.
destruct Active as[->| ->];[|contradiction].
refine(YmvG s t YmvC w A _ E).
pose proof(Ybg(strlit "r")Ymv2 eq_refl s t None E I)as R.
unfold YmvC;cbn[eval];rewrite R;reflexivity.
Qed.
End QewM.
Module QewN.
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
Import QaP QeQ Qay QbM QT QN.
Import Parameters.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import ListNotations.
Import Qdsb QewL QewM Qa8 Qbx Qpk Qyr.
Definition cap(_:exp 64)(_:prog 64):=Some 100000000000000.
Definition table0:=YaiQ.
Lemma sound0 F:@Ydq F(YaI table0).
Proof. exact YaiR. Qed.
Definition amount1:=Eval vm_compute in match normal_quote_using cap(YaI table0) (Yh guestFn_ssz_split_var_list)with Some n=>n|None=>0 end.
Print amount1.
Definition row1:=Eval vm_compute in match Yda(YaI table0)split_row with Some n=>n|None=>0 end.
Definition table1:=table0|+ (strlit "ssz_split_var_list",amount1).
Lemma sound1 F:@Ydq F(YaI table1).
Proof.
refine(YlX _ _ _(Yh guestFn_ssz_split_var_list)_ _(sound0 F)_ _).
- vm_compute;reflexivity.
- refine(YCj cap _(sound0 F)_ _ _ _).
+unfold Yh;cbn[guestFn_ssz_split_var_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YleL _ split_row _ row1 _(Ymv7 _ _ _ _(Ymv9 F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YdY _(sound0 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount2:=Eval vm_compute in match normal_quote_using cap(YaI table1) (Yh guestFn_decode_bytes_list)with Some n=>n|None=>0 end.
Print amount2.
Definition row2:=Eval vm_compute in match Yda(YaI table1)Ymv2 with Some n=>n|None=>0 end.
Definition table2:=table1|+ (strlit "decode_bytes_list",amount2).
Lemma sound2 F:@Ydq F(YaI table2).
Proof.
refine(YlX _ _ _(Yh guestFn_decode_bytes_list)_ _(sound1 F)_ _).
- vm_compute;reflexivity.
- refine(YCj cap _(sound1 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_bytes_list body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YleL _ Ymv2 _ row2 _ YmvH s r t k M E Nt W).
refine(YdY _(sound1 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount3:=Eval vm_compute in match normal_quote_using cap(YaI table2) (Yh guestFn_ssz_check_offsets)with Some n=>n|None=>0 end.
Print amount3.
Definition row3:=Eval vm_compute in match Yda(YaI table2)Ymv1 with Some n=>n|None=>0 end.
Definition table3:=table2|+ (strlit "ssz_check_offsets",amount3).
Lemma sound3 F:@Ydq F(YaI table3).
Proof.
refine(YlX _ _ _(Yh guestFn_ssz_check_offsets)_ _(sound2 F)_ _).
- vm_compute;reflexivity.
- refine(YCj cap _(sound2 F)_ _ _ _).
+unfold Yh;cbn[guestFn_ssz_check_offsets body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YleL _ Ymv1 _ row3 _(Ymv7 _ _ _ _(Ymv8 F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YdY _(sound2 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount4:=Eval vm_compute in match normal_quote_using cap(YaI table3) (Yh guestFn_decode_payload)with Some n=>n|None=>0 end.
Print amount4.
Definition table4:=table3|+ (strlit "decode_payload",amount4).
Lemma sound4 F:@Ydq F(YaI table4).
Proof.
refine(YlX _ _ _(Yh guestFn_decode_payload)_ _(sound3 F)_ _).
- vm_compute;reflexivity.
- refine(YCj cap _(sound3 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_payload body loop_obligations];repeat split.
+vm_compute;reflexivity.
Qed.
Definition amount5:=Eval vm_compute in match normal_quote_using cap(YaI table4) (Yh guestFn_decode_requests)with Some n=>n|None=>0 end.
Print amount5.
Definition row5:=Eval vm_compute in match Yda(YaI table4)Ymv3 with Some n=>n|None=>0 end.
Definition table5:=table4|+ (strlit "decode_requests",amount5).
Lemma sound5 F:@Ydq F(YaI table5).
Proof.
refine(YlX _ _ _(Yh guestFn_decode_requests)_ _(sound4 F)_ _).
- vm_compute;reflexivity.
- refine(YCj cap _(sound4 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_requests body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YleL _ Ymv3 _ row5 _(Ymv7 _ _ _ _(YmvA F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YdY _(sound4 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
Definition amount6:=Eval vm_compute in match normal_quote_using cap(YaI table5) (Yh guestFn_decode_stateless_input)with Some n=>n|None=>0 end.
Print amount6.
Definition row6:=Eval vm_compute in match Yda(YaI table5)Ymv4 with Some n=>n|None=>0 end.
Definition table6:=table5|+ (strlit "decode_stateless_input",amount6).
Lemma sound6 F:@Ydq F(YaI table6).
Proof.
refine(YlX _ _ _(Yh guestFn_decode_stateless_input)_ _(sound5 F)_ _).
- vm_compute;reflexivity.
- refine(YCj cap _(sound5 F)_ _ _ _).
+unfold Yh;cbn[guestFn_decode_stateless_input body loop_obligations];repeat split.
intros extra Q;injection Q as<-;intros s r t k M E Nt W.
eapply N.le_trans.
*refine(YleL _ Ymv4 _ row6 _(Ymv7 _ _ _ _(YmvB F)eq_refl eq_refl ltac:(lia))s r t k M E Nt W).
refine(YdY _(sound5 F)_ _ _);vm_compute;reflexivity.
*vm_compute;discriminate.
+vm_compute;reflexivity.
Qed.
End QewN.
Module QewO.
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
Import QaY QT Qa01 Qa8 Qn0 QbT Qao QQ QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qbx.
Import panProps.
Import Qro QnS Qa00.
Local Opaque evaluate Yi.
Import QaP Qa31 Qa32 QaY QT Qa8 Qn0 QbT Qao QQ QN Qbx Qro QnS QkL QjN Qtn QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qyr QxK Qo4 Qj4 QdA.
Import Qa38 QJ QkT QtQ Qa3c Qfl QdW0 QewN QG Qog.
Definition decoder_call_price:=Eval vm_compute in match Yda(YaI table6)YaiS with Some k=>k|None=>0 end.
Example decoder_call_quote:Yda(YaI table6)YaiS=Some decoder_call_price.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_host_price:=1+((YA Y8r+1823)+(YA YadA+(Yab3+decoder_call_price))).
Theorem mapped_host_decoder_work {F} (s:state 64 F):mapped s ->sh_memaddrs s=sharedDomain ->QbT.Ybq s(Yh guestFn_decode_host_input)mapped_host_price.
Proof.
intros M Dom;change(Yh guestFn_decode_host_input)with(Seq Y8r YadA).
apply Yr1.
- apply YaX4;intros vs p ls sh[= <-]L;unfold lookup_code in L;rewrite(proj1 M),precheck_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
intros r t k;exact(Yaau(set_locals ls(dec_clock s))r t k M).
- intros mid A;pose proof(YI _ _ _ _ A M)as Mm;destruct(evaluate_invariants _ _ _ _ A)as(_&Sh&_).
unfold YadA;apply YaKk with(post:=fun _=>True);[exact Mm| |].
+intros ps p ret ls D;rewrite input_blob_decl in D;injection D as<- <- <-;split;[|auto].
exact(Yab4(set_locals ls(dec_clock mid))Mm(eq_trans Sh Dom)).
+intros u ls Mu _ r t k;exact(YdY _(sound6 F)_ _ decoder_call_quote(set_locals ls u)r t k Mu).
Qed.
Definition caught_decode_price:=YA Yf4+(mapped_host_price+Yaic).
Lemma caught_decoder_work {F}:@Yaij F Yf4 caught_decode_price.
Proof.
intros s M D;apply YaKe;[exact M| |exact Yaid].
intros ps p ret ls Fn.
assert(Decl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)))by(vm_compute;reflexivity).
rewrite Decl in Fn;injection Fn as _<- _;exact(mapped_host_decoder_work(set_locals ls(dec_clock s))M D).
Qed.
Definition main_marks(p:prog 64):option N:=match p with|panLang.Call(Some(_,Some _))_ _=>Some caught_decode_price|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "memzero")then YaXA p else None|DecCall _ _ f _ _=>if bool_decide(f=strlit "serialize_result")then Some Yaie else None|_=>None end.
Definition main_clear_price:=YA Ya1n+scan_steps 36 65 32.
Example main_sites:marked_regions main_marks Ya1o= [(Ya1n,main_clear_price);(Yf4,caught_decode_price);(Ya1e,Yaie)].
Proof. vm_compute;reflexivity. Qed.
Definition main_callees hash verify f:=if bool_decide(f=strlit "htr_new_payload_request")then Some hash else if bool_decide(f=strlit "verify_stateless_new_payload")then Some verify else YaI Yaih f.
Definition main_tail_quote hash verify:=region_quote main_marks(fun _ _=>None) (main_callees hash verify)Ya1o.
Definition main_tail_fixed:=Eval vm_compute in caught_decode_price+1886.
Lemma main_tail_affine h v:main_tail_quote h v=Some(main_tail_fixed+h+v).
Proof.
change(Some(2+(84+(2+(84+(1+(299+(2+(2+(1+(caught_decode_price+(2+(84+(1+((3+h)+(2+(v+Yaie))))))))))))))))=Some(main_tail_fixed+h+v)).
f_equal;change Yaie with 1317.
assert(E:main_tail_fixed=caught_decode_price+1886)by(vm_compute;reflexivity);rewrite E;lia.
Qed.
Local Opaque YaI Yaih main_marks caught_decode_price Yl7m mapped_host_price.
Theorem initial_main {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->YbZ root start(Yh guestFn_htr_new_payload_request)hash ->YbZ root start(Yh guestFn_verify_stateless_new_payload)verify ->YbZ root start(Yh guestFn_main) (Yl7m+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ Yl7k _ _ _ _ checked_initial).
apply(Y2d main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Ydr;exact(Yaii _ _ _ _ _ D Q).
- apply YS4;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Ydr;intros s r t k M;exact(YaX8 s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yajf _ _ _ _ Reach)Shared)r t k).
+apply Ydr,Yaif.
- apply YajN.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl7p/\phase_ok Main(Yl7m+main_tail_fixed).
Proof.
split;[exact Yl7r|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(initial_main QG.entry_call(set_clock k s0)hash verify(YamC guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
Print main_tail_fixed.
End QewO.
Module QewP.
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
Import QaY QT Qa8 QN.
Open Scope N_scope.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import Qbx.
Import panProps.
Local Opaque evaluate Yi.
Import QaP QaY QT Qa8 QN Qbx QjN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qyr QxK Qj4 QdA.
Import QJ QkT QtQ Qa3c Qfl QdW0 QG Qog QdJ4 QewO.
Import ListNotations.
  Definition YmvI:=[strlit "evm_init";strlit "fork_init"].
Definition YmvJ:=List.fold_left requote YmvI Yl7j.
Lemma YmvK {F}:@Ydq F(YaI YmvJ).
Proof.
intros f ps p ret price D Q s r t k M.
assert(Env:Yhi p s(YaI Yl7j)).
{ intros g args body sh n L V. apply Ydr.
exact(Yl7k _ _ _ _ _ L V). }
exact(YkPE p s YmvI Yl7j Env f ps p ret price D Q s r t k(reached_root _ _)M).
Qed.
Definition YmvL:=fine_prefix 14(YaI YmvJ) (Yh guestFn_main).
Definition short_price:N:=Eval vm_compute in match fst YmvL with Some v=>v|None=>0 end.
Print short_price.
Example short_checked:YmvL=(Some short_price,Ya1o).
Proof. vm_cast_no_check(eq_refl(Some short_price,Ya1o)). Qed.
Local Opaque YaI Yaih main_marks caught_decode_price short_price mapped_host_price.
Theorem YmvM {F} root(start:state 64 F)hash verify:sh_memaddrs start=sharedDomain ->YbZ root start(Yh guestFn_htr_new_payload_request)hash ->YbZ root start(Yh guestFn_verify_stateless_new_payload)verify ->YbZ root start(Yh guestFn_main) (short_price+(main_tail_fixed+hash+verify)).
Proof.
intros Shared Hash Verify;apply(reached_prefix_sound root start 14 _ YmvK _ _ _ _ short_checked).
apply(Y2d main_marks(fun _ _=>None) (main_callees hash verify) (reached root start) (fun _=>true)).
- intros;eapply reached_child;eassumption.
- intros f ps p sh n D Q;unfold main_callees in Q;destruct(bool_decide(f=strlit "htr_new_payload_request"))eqn:H.
+apply bool_decide_spec in H;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(Yh guestFn_htr_new_payload_request,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Hash.
+destruct(bool_decide(f=strlit "verify_stateless_new_payload"))eqn:V.
*apply bool_decide_spec in V;subst f;injection Q as<-.
assert(Fn:FLOOKUP Yi(strlit "verify_stateless_new_payload")=Some([(strlit "si",One)],(Yh guestFn_verify_stateless_new_payload,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;exact Verify.
*apply Ydr;exact(Yaii _ _ _ _ _ D Q).
- apply YS4;intros q n Member;rewrite main_sites in Member.
destruct Member as[Eq|[Eq|[Eq|[]]]];injection Eq as<- <-.
+apply Ydr;intros s r t k M;exact(YaX8 s(local_arg "z32") (panLang.Const(n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)r t k).
+intros s r t k Reach M;exact(caught_decoder_work s M(eq_trans(Yajf _ _ _ _ Reach)Shared)r t k).
+apply Ydr,Yaif.
- apply YajN.
- exact(main_tail_affine hash verify).
Qed.
Theorem startup_phases:phase_ok Oversized Yl7p/\phase_ok Main(short_price+main_tail_fixed).
Proof.
split;[exact Yl7r|].
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome hash verify H V.
pose proof(YmvM QG.entry_call(set_clock k s0)hash verify(YamC guestAst _ s0 D)H V)as W.
rewrite<-!N.add_assoc in*;exact W.
Qed.
End QewP.
