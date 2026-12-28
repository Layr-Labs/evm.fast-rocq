From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0012 ProofBatch0004 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0011 ProofBatch0001 ProofBatch0009 ProofBatch0029 ProofBatch0018 ProofBatch0013 ProofBatch0030 ProofBatch0043 ProofBatch0060 ProofBatch0068 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0037 ProofBatch0059 ProofBatch0038 ProofBatch0042 ProofBatch0069 ProofBatch0008 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0003 ProofBatch0007 ProofBatch0054 ProofBatch0051 ProofBatch0024 ProofBatch0023 ProofBatch0016 ProofBatch0015 ProofBatch0045 ProofBatch0046 ProofBatch0026 ProofBatch0019 ProofBatch0036 ProofBatch0035 ProofBatch0161 ProofBatch0160 ProofBatch0154 ProofBatch0163 ProofBatch0149 ProofBatch0078 ProofBatch0079 ProofBatch0073 ProofBatch0039 ProofBatch0151 ProofBatch0063 ProofBatch0080 ProofBatch0152 ProofBatch0052 ProofBatch0021 ProofBatch0156 ProofBatch0119 ProofBatch0155 ProofBatch0112 ProofBatch0157 ProofBatch0040 ProofBatch0010 ProofBatch0017 ProofBatch0041 ProofBatch0020 ProofBatch0027 ProofBatch0025 ProofBatch0162 ProofBatch0158 ProofBatch0070 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0002.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem asmProps.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word pan_to_word.
From Galette.cakeml.pancake.semantics Require panSem panProps crepSem crepProps pan_commonProps loopSem loopProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations BaselineCompiler SourceDeclarations MachineConfigCorrect MachineInterference SourceFacts BackendConfigFacts BaselineArtifactLayout.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang backend_common stackLang stack_to_lab lab_filter stack_alloc word_to_stack stack_rawcall stack_remove stack_names backend data_to_word bvl_to_bvi labLang lab_to_target word_to_word wordConvs word_depth word_alloc word_simp word_inst word_cse word_copy word_unreach word_remove.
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

Module QdMZ.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Import Qbc Qax QJ QchR QchS Qbyq QbUW QbKz QtR QbCn QfT.
Import Qc78 QdMY.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Ltac member:=apply seek_in;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(function_body f)in change(function_body f)with b.
Import QcJD QbPm QcJE QbPn QbCf.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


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
Local Ltac put_with T:=seq ltac:(eapply(t_calls s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(calls_word s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_load].
Local Ltac u256_at:=eapply(calls_u256 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(t_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|eapply(t_closed_assign s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply calls_sort_list;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);inside.
Lemma has_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry E(strlit "htab_has")[Var Local x;a].
Proof.
intros In s b ls rt S (vs & Args & Look & _) u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as <-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine(quick_call s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(truncate_row_segments s1 s hp r Row(encoding_domain s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(row_segment_away X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(row_segments_below s1 hp r c k Row Seg)C).
Qed.
Lemma kept_body_visited I:List.In(strlit "sc",Stor)I ->visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry I kept_body.
Proof.
intro In;unfold kept_body.
eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|apply has_on;exact In|apply calls_has|reflexivity|].
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);inside.
Qed.
Lemma kept_last E I rest:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->List.In(strlit "sc",Stor)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->
excludes_site quick_mark quick_allow rest=true ->
visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While kept_guard kept_body)rest))).
Proof.
intros Wi Ik Is Dk Di Dh Off s S0 t Path;pose proof(sem_within s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Hit:quick_mark(function_body guestFn_htab_has)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & C & T1)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path;match goal with Ev:eval s _=Some _ |- _=>cbn[eval]in Ev;injection Ev as <- end.
pose proof(sem_forget s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(sem_forget s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(sem_value s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv & h & Lr & _ & (o & n & -> & _)).
assert(C0:counting s1 hp rows R out Q records zones d0 I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold has_word;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(reach_first _ _ _ _ T1)as[(Eq & _)|(q1 & u1 & C1 & T2)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C1;subst;clear C1 T1.
{ pose proof(excluded_reach _ _ quick_closed (Assign Local(strlit "i")(panLang.Const(n2w 0))) _ _ _ (proj1(proj1(proj1 S1))) eq_refl T2)as Bad;congruence. }
match goal with A:evaluate(Assign _ _ _,_)=(None,_)|-_=>destruct(assign_none _ _ _ _ A)as(v & Ev & ->);cbn[eval]in Ev;injection Ev as <-;clear A end.
set(e:=set_var(strlit "i")_ _)in *;clearbody e.
destruct(reach_first _ _ _ _ T2)as[(Eq & _)|(q2 & u2 & C2 & T3)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C2;subst;clear C2 T2.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(mapped_preserved _ _ _ _ Run(proj1(proj1(proj1 C0))))as M end.
pose proof(excluded_reach _ _ quick_closed _ _ _ _ (proj1 M) Off T3)as Bad;congruence. }
rename u2 into e;clear S S0 S1 S2 Lr s.
remember(clock e)as fuel eqn:Hf;revert e Hf C0 T3.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
assert(Sd:counting s1 hp rows R out Q records zones d0 I(dec_clock s))by(destruct S as(Sx & Rx);split;[exact(sem_same s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl Sx)|exact Rx]).
destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(kept_body_visited I Is _ (proj1 Sd) _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(byte_flow_sound kept_body eq_refl _ _ _ Run)as Fl;
destruct Alt as[->| ->];[|contradiction Fl];
refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);
match goal with G:eval s kept_guard=Some _,Nz:_<>n2w 0|-_=>exact(counting_step s1 hp rows R out Q records zones d0 I (dec_clock s) z _ Ik Dk Di Dh Sd G Nz Run) end end.
Qed.
Theorem quick_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry [(strlit "dst",Dst);(strlit "ad",Acct)](function_body guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore) ltac:(eapply(calls_bytes s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_const]).
eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore) ltac:(apply(calls_mark s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore) ltac:(eapply calls_sorted_keys;known).
vd plus_nine.
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed);[inside|vt].
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_htab_has) quick_entry quick_mark quick_allow eq_refl quick_closed _ ((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply calls_get_storage;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply calls_be).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(see_quick_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|vt].
vd ltac:(eapply d_reads;known).
vb ltac:(vignore) ltac:(eapply calls_read_keys;known).
eapply(kept_last _((strlit "rk",Keys 32)::(strlit "sc",Stor)::base));[inside|member|member|inside|inside|inside|inside].
Qed.
End Encoding.
End QdMZ.

Module QdM0.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Import Qnt Q5U.


Import QnO Qa5 Qkr Qio Qgg QTh QTp Qbi QuQ Qeo QaL QaR.
Import QwP QbM QeO Qjj QlI.
Import QlN Q7J Qh2 QdL Qh8.

Import Qaff Qeg.
Import list.

Import Qaeh.

Import QbFG Qc7j QbCn QcKh QdMZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QayX QiB Qt3 QfI Qcw QG Qey Qar Qtj Qde QaEl QaCt QaEm Qse QhT QQ QeX Qd0.

Import Qav2.
Import Qaah Qaxw QapT Qaxd.
Import QaS5.
Import Qdy QaB QsY Qsh QjQ QcT.
Import Qh2 Q7J.
Import QazT QaUh.
Import QaPw.

Import QmP Qq5 QCE Qnt.
Import QkV.
Import Qa08 QlN Qri QvF Qv4 Qo4 Qfq Qzj.
Import Qhw QO5 QOR QO4 QPd QlV QIk Qam.

Import QaZJ QaYp Qa09 Qa4S QfB QkS QcM Qat QaM.

Import Qa6l Qa6m Qac QkN QhH QaSm Qe8 Qb9 Qeh Qkv Qae Qad.


Import Qa7z QGx QNb Qgf QfB.

Import Qa8P QjI.

Import Qbav Qbcd.

Import Qbyc Qcf QbR Qcv Qax Qf2 QgR QT.


Import Qbc QbBU QchR QchS QbPn QbCf QbF1 QbKA QbPm.
Definition sound_account {F}(en:state 64 F):=(returned_at (function_body guestFn_bal_encode_account) en (function_body guestFn_htab_keys) local_rows /\ quick_members (function_body guestFn_bal_encode_account) en).
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S (vs & Args & Look & _) u Reach;pose proof S as(En & h & H & Ho).
destruct(Ho p _ Ip)as(pv & Lp & (d & -> & Bd));destruct(Ho m _ Im)as(mv & Lm & (f & l & -> & Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as <-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> & Ld & La).
pose proof(enc_heap s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(encoding_frame s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as <- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(reach_first _ _ _ _ Reach)as[(_ & Eq)|(q & y & C & Tail)].
- subst u;split;[intros x z v At Run;exact(account_visited X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run)|intros x z v kq At Run Wq;exact(quick_visited X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)].
- let k:=eval hnf in(function_body guestFn_bal_encode_account)in change(function_body guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(excluded_reach account_mark child_allow child_closed a st _ _ ltac:(exact(proj1(proj1 En))) ltac:(vm_compute;reflexivity) Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones).
Hypothesis Rd:builder_ready X s1 hp acc rows R out Q.
Hypothesis Wc:with_catalog X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(is_list s1 R records).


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
Local Ltac put_with T:=seq ltac:(eapply(t_calls s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac word_at:=eapply(calls_word s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply wordy_load].
Local Ltac u256_at:=eapply(calls_u256 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(t_close s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply stable_minus;discriminate|eapply(t_closed_assign s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac list_field k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply calls_sort_list;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(visit_bind s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(ignore_call s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);inside.
Local Ltac vsq T:=eapply(visit_seq s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account [] access_tail.
Proof.
unfold access_tail.
vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_const|known]).
vb ltac:(vi) ltac:(eapply calls_account_keys;known).
vsq ltac:(eapply t_call;eapply calls_sort_keys;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(visit_dec0 s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(visit_loop_off s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed _ [(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply calls_item).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(t_within s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True) _ _ _);[inside|eapply t_set0|inside]
|refine(t_within s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv (fun _=>True) _ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi) ltac:(eapply calls_alloc;first[apply wordy_op|known]).
eapply(visit_dec s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(last_loop s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed _ [(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply calls_get_account;known).
bind_with ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi) ltac:(eapply calls_get_account;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]) ltac:(eapply(calls_encode X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0 (function_body guestFn_bal_encode_account) sound_account account_mark account_allow eq_refl account_closed);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y (u:state 64 F) hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M & _ & (hp & rows & Q & parts & records & zones & _ & Rd & Wc) & _).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M (n2w 0) s _).
split;[exact(encoding_start X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_ & _ & _ & _ & _ & H & _ & _);exact H|intros x c []]].
Qed.
End QdM0.

Module Qcid.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 QbCn.
Import Qb1o.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition items_env (j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a (kx:N ->Prop) kb kn kr h:w2n r<=domain_top+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(domain_top+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=domain_top+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn (items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (inner 0 (account_loop 0)) (items_env (n2w 0) cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=domain_top+100 /\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold domain_top in *;lia|split;[change (w2n (n2w 0:word 64)) with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0 (j & cs & w1 & -> & Fc & Jc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold item_rate,domain_top in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied [panSem.Val (Word (?b+?h)%w);_;panSem.Val (Word (?c-_)%w)] _ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite (add_one j) by (unfold wrap,domain_top in *;lia);lia|numerals;lia]]].
+ apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,domain_top in *;lia).
destruct(QbCm.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End Qcid.

Module QctQ.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 QbCn Qcid.
Import Qb1o.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition slots_env (i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Lemma sorted_items k p n kd tm:k<=sort_by[p;ValWord n;ValWord(n2w 40);kd;tm] ->k<=60000+300000*w2n n /\(half<=w2n n ->k<=625000000000).
Proof.
intro S;destruct(sort_by_forty p n kd tm)as(A & B);split;[lia|intro Big;pose proof(B Big)as C].
assert(D:copy_steps domain_size+1000<=625000000000)by(vm_compute;discriminate);lia.
Qed.
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200)+10000000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 80 n) (account_loop 0) (slots_env (n2w 0) q0 w0 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+10000000000000000 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(sorted_items _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(15?=40)=Lt) end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _ /\_ |- _=>destruct S as(Sa & Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a0+2001000000000+k9) _ _ _ _ _) end.
* sums;unfold domain_top in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=domain_top+41) by (sums;unfold domain_top in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2 (try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QctQ.

Module QdM1.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 QbCn Qcid.
Import Qb1o.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Import QctQ.
Theorem slots_bounded n ks cnt sc mark p d ad acc tmp q0 w0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200-w2n p)+1400000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 80 n) (account_loop 0) (slots_env (n2w 0) q0 w0 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1 (panSem.RStruct [ValWord ks;ValWord cnt]) sc mark p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+1400000000000000 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(sorted_items _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(15?=40)=Lt) end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _ /\_ |- _=>destruct S as(Sa & Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a0+2001000000000+k9) _ _ _ _ _) end.
* sums;unfold domain_top in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=domain_top+41) by (sums;unfold domain_top in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2 (try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdM1.

Module Qc79.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 QbCn Qcid QctQ.
Import Qb1o Qbyq.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Local Opaque string_steps from_be_steps.
 
Definition tail_env (kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=20000.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a (kx:N ->Prop) kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 1) (tail_env (n2w 0) (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q slots (ValWord sc) mark w1 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots (ValWord sc) mark w1 p d ad acc tmp /\w2n kept<=w2n i<=read_limit /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;unfold read_limit;split;lia].
- intros l0 w2 a0 (i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in *;lia|split;intro G].
+ change (EL 1 [panSem.Val (Word ks);panSem.Val (Word cnt)]) with (panSem.Val (Word cnt)) in G;cbv beta iota in G.
apply signed_true in G;[destruct G as [G1 G2]|unfold read_limit,half in *;lia].
assert(Ci:w2n i+1<=read_limit) by (lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,key_member_cost,get_price,read_limit in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,key_member_cost,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,read_limit in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 2) (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k) by (intros k Hk;apply Hx;unfold slot_rate,domain_top in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold domain_top in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a (kx:N ->Prop) kb kn kr h:w2n p<=domain_top+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(domain_top+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=domain_top+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) w' k) ->
goes encode_table (Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 (n2w 0) q0 slots sc mark w0 p d ad acc tmp) w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn [Nat.add].
apply(open_loop (fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=domain_top+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold domain_top in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0 (i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True) by auto.
split;[apply Hx;unfold after,slot_rate,domain_top in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qc79.

Module QdM2.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 QbCn Qcid QctQ Qc79.
Import Qb1o Qbyq.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(15?=40)=Lt)|exact(eq_refl:(15?=32)=Lt)|exact(eq_refl:(15?=24)=Lt)|exact(eq_refl:(15?=16)=Lt)] end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header (d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<domain_top ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=domain_top+9 ->
inside (d+h)%w (w2n (np-(d+n2w 9))%w) ->
w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n (h+(np-(d+n2w 9)))%w<=domain_top+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold domain_top in *;lia) ltac:(lia)).
destruct(close_list d np h D (conj H1 H9) ltac:(lia) ltac:(unfold domain_top in *;lia) In) as (El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n (h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n (d+n2w 9)%w)) by (rewrite (cursor_add h (np-(d+n2w 9))%w) by (unfold domain_top in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia) ltac:(lia) In) as (E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<domain_top,Ep:w2n (?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied [panSem.Val (Word (?d+?h)%w);_;_] _,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:is_loop p=false ->goes T (Datatypes.S n) p e0 w a kx kb kn kr ->QtR.vc T (goes T n) p e0 w a kx kb kn kr.
Proof. destruct p;cbn [is_loop];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=domain_top+9) by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9)) by (numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with (h:=a0) end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops (n:nat) (p:prog 64):prog 64:=match p with
| Seq (While _ _) q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 5 (function_body guestFn_bal_encode_account)) in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 2 (function_body guestFn_bal_encode_account)) in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta [after_loops guestFn_bal_encode_account function_body panLang.body] in (after_loops 1 (function_body guestFn_bal_encode_account)) in exact p).
Ltac joins_with G:=cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=2110000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(domain_top+10000-w2n (d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 60 n) codes_rest ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=domain_top+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n (np-(d+n2w 9))%w=w2n np-w2n st9) by (apply sub_value;change (w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->w2n p+9<=w2n q<=domain_top+50 ->
a<=850000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(domain_top+10000-w2n (d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 170 n) kept_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
stage 1270000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 1690000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 2110000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof (codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdM2.

Module QdM3.
Import QdM1.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 QbCn Qcid QctQ Qc79.
Import QdM2.
Import Qb1o Qbyq.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Local Abbreviation spec_ok F:=(@QtR.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p (d:word 64) ad acc tmp w a (kx:N ->Prop) kr:
w2n (d+n2w 9)%w<domain_top ->w2n (d+n2w 9)%w+1<=w2n p<=domain_top+9 ->
a<=445000000000000+list_rate*(w2n p-w2n (d+n2w 9)%w) ->
(forall k,k<=account_base+account_rate*(domain_top+10000-w2n (d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table (Nat.add 180 n) reads_rest (tail_env kept (panSem.RStruct [ValWord ks;ValWord cnt]) sr hl4 i q slots sc mark w1 p (ValWord d) ad acc tmp) w a kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn [Nat.add].
set(st9:=(d+n2w 9)%w) in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof (kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr) as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change (d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w (kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_base+account_rate*(domain_top+10000-w2n (d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200 (function_body guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)] w 0 kx (fun _ _=>kx) (fun _ _=>kx) kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w) in *.
match goal with P:string_put _ _ |- goes _ _ _ ((_,_)::(_,panSem.Val (Word (?p+_)%w))::(_,panSem.RStruct [panSem.Val (Word ?ks);panSem.Val (Word ?cnt)])::(_,panSem.Val (Word ?sc))::(_,panSem.Val (Word ?mark))::(_,panSem.Val (Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<domain_top /\w2n st9+1<=w2n p<=domain_top+31) by
(plain;split;[assumption|rewrite cursor_add by (unfold domain_top in *;lia);lia]);
assert(Ha:a<=405000000000000+list_rate*(w2n p-w2n st9)) by (plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0 (Dt & Pt) Ha.
refine(slots_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 425000000000000 pA aA PA HA1.
match goal with K:local_rows (panSem.RStruct [panSem.Val (Word ?x);panSem.Val (Word ?y)]) |- _=>assert(Few:w2n y<=read_limit) by exact K;clear K end.
eapply reads_goes with (h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=445000000000000+list_rate*(w2n pA-w2n st9)) by (clear Few;unfold read_rate,read_limit in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof (reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr) as G;cbn [Nat.add] in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdM3.

Module QdM4.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ.
Import Qkv QDN QtR QD9.
Import QKx Q4E QacI QxI QdD QcE QaHH Qxh QbCm QaNS Q71 QbKI QaR9 Qa2t Qa7E QbdW.
Import QaUi Qb0H.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Import Qa7F QbCn QdM3 QcKg QbKA QbUX QcKh QbfM.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->Qbd0.spec_ok list_tail s (strlit "bal_encode_account") account_spec.
Proof.
intros Cap;eapply(QbUX.body_ok list_tail s encode_table 200 _ _ _ (function_body guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u (proj1 (Cap u R)) (proj2 (Cap u R)))|found|reflexivity|].
intros vs w kx kr Sh [Hx Hr].
destruct vs as [|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdM4.

Module QcKi.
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
Import Qfz QbA Qje QU Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qx3 Qq6 Qrg Qvt QEz.
Import QBM Qt4 Qagv QC1 QajA QajV Qaxy QbjM.
Import QaF QaN QJ QgH QaJ Qalb Qeh Qjm Qa2 QaD Qar QaH QIp QaE Qg4 Qat QY.
Import QapT Qav2 QaqH Qa7F QbfM.
Import QbX Qaxd QbjG QbV QSh Qad Qav Qa3.


Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(function_body guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation work_at:=(Qfz.work_at).
Import Qbo2.
 
Import QdM0 QdM4 QcKh.
Lemma nameless_few {F}(s:state 64 F) n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->work_at s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _ ((1+_)+0) _ (dec_work _ _ _ _ s 0 _ r t k E Nt W) _).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few (start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
prior_withdrawal_catalog caller bo arr pl rows n bs cell ->access_list_ready_band caller bs low arr ->
work_at (set_locals ls(dec_clock caller)) listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in *.
destruct(block_row_counts caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold heap_ptr_at in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[account_index_table]) ->exists r,represents_block_row caller bs row r /\instance_ready caller hq r /\forall b m,instance_segments r b m ->X b m /\Y b m).
{ intros row In;destruct(block_item caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(fresh_instance_is_reusable caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[account_index_table]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[account_index_table]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.table_address r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.table_address r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24 (catalog_keys X Y en hq acc R out) Ms Bs At _ _ Gb ltac:(lia) Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(builder_ready_frame X caller en hq acc grows R out Q eq_refl Rd).
- exact(with_catalog_frame X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=Eval vm_compute in few_scanned_cap.
Print few_list_literal.
Lemma few_list_checked:few_scanned_cap=few_list_literal /\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val & Dead).
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts(covered_both _ _ covered_archives covered_histories)))).
intros input ctxt s0 k (D & (_ & Sites & _) & Arch & Meter & Runs & _) en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite source_work_unfold in Work;exact(N.le_trans _ _ _ (dead_work _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs & Gb)|No].
2:{ refine(nameless_few en _ (fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(list_caller start en(proj1 M)At)as(caller & args & ls & rt & Enter & En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QbKe.access_list_from_history input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+journal_bytes):word 64).
assert(Lw:w2n low=w2n lg+journal_bytes)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(declaration_base _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QcKi.

Module Qbcm.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Definition tree_prereq f:=if bool_decide(f=strlit "ceil_log2") then Some(segment_price (function_body guestFn_ceil_log2) 64) else normal_lookup (add_with_ticks entry_prices (strlit "max")) f.
Definition tree_loops(g:exp 64)(b:prog 64):option N:=Some(34000000000000).


Definition tree_price:N:=82068190993137.
Lemma tree_checked:normal_quote_using tree_loops tree_prereq merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma tree_env {F}:@normal_env F tree_prereq.
Proof.
intros f args p sh n L;unfold tree_prereq;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros [= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP guest_table(strlit "ceil_log2"))=Some(function_body guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as <-.
refine(tick_callee_work _ _ _ _ _ L _ _).
+ vm_compute in L;injection L as <- _ <-;reflexivity.
+ intros vs body ls rt E;apply terminating_of_mapped;exact(lift_unconditional _ _ ceil_log_callee vs _ _ _ E).
- exact(add_with_ticks_sound _ _ entry_prices_sound _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations tree_loops F merkle.
Proof.
repeat split;intros extra [= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _ (tick_work merkle_loop rows_price ltac:(vm_compute;reflexivity) (terminating_of_mapped _ _ rows_capped) s r t k M E G W) _);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _ (tick_work extend_loop (window_budget 32*2) ltac:(vm_compute;reflexivity) (terminating_of_mapped _ _ extend_cost) s r t k M E G W) _);vm_compute;discriminate.
Qed.

Theorem tree_work {F}:@fine_budget F statement_steps merkle tree_price.
Proof. exact(normal_quote_using_sound tree_loops tree_prereq tree_env merkle tree_price priced_rows tree_checked). Qed.
End Qbcm.

Module QbhR.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Definition chunk_env(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some Qbcm.tree_price else None.
Lemma chunk_sound {F}:@normal_env F chunk_env.
Proof.
intros f ps p sh n D;unfold chunk_env;destruct(bool_decide _) eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros [= <-].
rewrite merkle_decl in D;injection D as <- <- <-;exact tree_work.
Qed.
Definition chunk_fee:=Eval vm_compute in match normal_quote chunk_env build_body with Some n=>n|None=>0 end.
Print chunk_fee.
Lemma chunk_bound {F}:@fine_budget F statement_steps build_body chunk_fee.
Proof. refine(normal_quote_sound _ chunk_sound _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w (s:state 64 F) j:=exists m,m+j=16 /\mapped s /\tree_state m s /\has_word s nkey w /\(m=16 ->w2n w<=offset 16).
Lemma build_fine {F} w (s:state 64 F):walk_inv w s 16 ->Qfz.work_at s build_loop (statement_steps build_loop+(statement_steps build_loop+chunk_fee)*16).
Proof.
intros Inv r t k E Good W;refine(ranked_fine_work statement_steps outer_guard build_body (walk_inv w) chunk_fee _ 16 s r t Inv E Good k W).
intros x j v o u (m & Sum & M & St & N & End) G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia) St N)in G.
destruct(N.ltb_spec (offset m)(w2n w))as[More|Done];[|injection G as <-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(chunk_bound (dec_clock x) _ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(byte_flow_sound build_body ltac:(vm_compute;reflexivity) _ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w (dec_clock x) u M L St N More Step)as(T & H & B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(mapped_preserved _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End QbhR.

Module Qbmz.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Definition build_fee:=statement_steps build_loop+(statement_steps build_loop+chunk_fee)*16.
Definition fold_fee:=segment_base finish_tree+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work progressive_tail (1+(build_fee+fold_fee)).
Lemma tree_tail_work {F}:@fine_budget F statement_steps progressive_tail tail_fee.
Proof.
intros s r t k M E G W;refine(declaration_work_sound progressive_tail s (1+(build_fee+fold_fee)) _ r t k E G W).
rewrite(proj2 progressive_shape).
intros a [= <-] b [= <-] c [= <-].
set(u:=set_var szname (ValWord(n2w 1))(set_var off (ValWord(n2w 0))(set_var kname (ValWord(n2w 0))s))).
change(Qfz.work_at u (Seq build_loop finish_tree) (1+(build_fee+fold_fee))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,has_word,u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey) as[[[w]|?|? ?]|] eqn:N.
{ apply seq_work_after.
- apply(build_fine w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(tree_rounds w 16%nat 0 u eq_refl Mu St N ltac:(discriminate)) z Run)as(i & Le & Ki).
pose proof(mapped_preserved _ _ _ _ Run Mu)as Mz.
pose proof(finish_known z i Mz Ki Le)as Bound.
pose proof(source_segment_bound finish_tree z j ltac:(vm_compute;reflexivity) (proj1 Mz) Work)as Cost.
unfold fold_fee;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn [eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply seq_work_after;change build_loop with(While outer_guard build_body).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite source_work_unfold in Work;cbn [work_layer]in Work;unfold QbA.enters_loop in Work;rewrite Bad in Work;injection Work as <-;unfold build_fee;apply N.le_add_r.
Qed.
End Qbmz.

Module Qbpa.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Fixpoint prefix_fee (p:prog 64):N:=match p with
| DecCall _ _ f _ q=>statement_steps p+(match normal_lookup entry_prices f with Some n=>n|None=>0 end+prefix_fee q)
| _=>tail_fee end.
Lemma prefix_node {F} key sh f args q n:normal_lookup entry_prices f=Some n ->
@fine_budget F statement_steps q (prefix_fee q) ->
@fine_budget F statement_steps (DecCall key sh f args q) (prefix_fee (DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn [prefix_fee];rewrite P.
refine(entry_binding_work _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt (vs & A & L & Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [p sr]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros x y j;apply(entry_prices_sound _ _ _ _ _ D P);exact M.
Qed.
Definition progressive_fee:=Eval vm_compute in prefix_fee progressive.
Print progressive_fee.
Lemma progressive_fine {F}:@fine_budget F statement_steps progressive progressive_fee.
Proof.
assert(Q:prefix_fee progressive=progressive_fee)by(vm_compute;reflexivity);rewrite <- Q.
do 3 (eapply prefix_node;[vm_compute;reflexivity|]).
exact tree_tail_work.
Qed.
End Qbpa.

Module QbhS.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Definition roots:=entry_prices |+ (strlit "merkleize",Qbcm.tree_price) |+ (strlit "merkleize_progressive",progressive_fee).
Lemma roots_ok {F}:@normal_env F (normal_lookup roots).
Proof.
exact(put_body_bound _ _ _ _ _ _ (put_body_bound _ _ _ _ _ _ entry_prices_sound merkle_decl tree_work) progressive_decl progressive_fine).
Qed.
Definition before_lists:=map strlit ["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left add_with_ticks before_lists roots.
Definition leaf_sound {F}:@normal_env F (normal_lookup leaves):=
fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) before_lists
(fun a b H _=>add_with_ticks_sound a b H) before_lists roots (fun b H=>H) roots_ok.
Eval vm_compute in List.map (normal_lookup leaves) before_lists.
End QbhS.

Module QbrN.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Definition scan_address:=slot (Var Local roots_key) i_key 32.
Definition moving_fee g b n:=statement_steps (While g b)+(statement_steps (While g b)+n)*window_budget 32.
Lemma moving_work {F} g b n (K:state 64 F->Prop):
(forall s,K s->K(dec_clock s)) -> no_loop_control b=true ->
(forall s,mapped s->K s->Qfz.work_at s b n) ->moves scan_address 32 K b ->
forall s,mapped s->K s->Qfz.work_at s (While g b) (moving_fee g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold moving_fee;refine(N.le_trans _ _ _ (ranked_fine_work statement_steps g b (fun x j=>mapped x /\K x /\ j=1+rank_at scan_address 32 x) n _ _ s r t (conj M(conj Inv eq_refl)) E Good k W) _).
- intros x j w z y (Mx & J & ->) G V L Step NT;split.
+ intros i A;exact(Cost (dec_clock x) Mx (Tick _ J) z y i Step NT A).
+ destruct z as[z|].
* destruct z;try lia;exfalso;exact(no_continue b Plain _ _ Step).
* destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy & a & A & In & A').
change(address_word scan_address x=Some a)in A.
exists(1+rank_at scan_address 32 y);split.
-- unfold rank_at;rewrite A,A';apply N.add_lt_mono_l;apply far_rank_decreases;[lia|exact In].
-- exact(conj(mapped_preserved _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,rank_window;lia.
Qed.
End QbrN.

Module QdM5.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Definition rb:=dispatch request_args request_functions.
Definition rg:=loop_guard request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,has_word s kind_key w->List.forallb(differs w) request_functions=true.
Lemma skipped {F}(s:state 64 F) i:unlisted s ->has_word s i_key i ->
evaluate(rb,s)=(None,set_var i_key (ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue /\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)kind_key)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(dispatch_rest request_args w _ s H (U w H));unfold step_i;rewrite evaluate_eqn;cbn [evaluate_body];rewrite(increment_eval _ _ _ (n2w 1) I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn [request_functions dispatch];rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn [evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F) j:=mapped s /\unlisted s /\j<=dimword 64 /\
(forall i,has_word s i_key i ->dimword 64-signed_index i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qfz.work_at s request_loop (statement_steps request_loop+(statement_steps request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(ranked_fine_work statement_steps rg rb no_kind_inv 1000 _ (dimword 64) s r t _ E Good k W).
- intros a j v z y (Ma & A & Cap & Rank) G Nz Tick Step NT.
destruct(signed_guard_taken a i_key (Var Local (strlit "n")) v G Nz)as(i & I & Low).
change(signed_index i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x & u & No & NC & Same)].
+ rewrite Yes in Step;injection Step as <- <-;split.
* intros h P;pose proof(source_segment_bound rb (dec_clock a) h ltac:(vm_compute;reflexivity) (proj1 Ma) P)as B;rewrite Yes in B;cbn [snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
* exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold has_word in Hw;cbn [set_var set_locals locals] in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold has_word in Hw;cbn [set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as <-.
rewrite(signed_index_step i 1 (dimword 64-1) Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+ rewrite No in Step;injection Step as <- <-;split.
* intros h P;pose proof(source_segment_bound rb (dec_clock a) h ltac:(vm_compute;reflexivity) (proj1 Ma) P)as B;rewrite No in B;cbn [snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
* destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdM5.

Module QcKj.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Definition rb:=dispatch request_args request_functions.
Definition rg:=loop_guard request_loop.
Definition dispatch_fee:N:=Eval vm_compute in match normal_quote (normal_lookup leaves) rb with Some n=>n|None=>0 end.
Print dispatch_fee.
End QcKj.

Module QdM6.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Definition leaf_loop_fee (g:exp 64)(b:prog 64):option N:=option_map (moving_fee g b)(normal_quote (normal_lookup leaves) b).
Lemma root_loop {F} g f args j price:List.In (f,j) hash_touches ->List.nth_error args j=Some scan_address ->
leaf_loop_fee g (counted_call f args i_key)=Some price ->
@fine_budget F statement_steps (While g (counted_call f args i_key)) (statement_steps (While g (counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(normal_quote _ _)as[n|]eqn:Q;[|discriminate].
intros [= <-] s r t k M E G W;refine(N.le_trans _ _ _ (moving_work g (counted_call f args i_key) n (fun _:state 64 F=>True) (fun _ _=>Logic.I) eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(normal_quote_sound _ leaf_sound _ _ Q a x y i Ma).
- apply(counted_call_moves hash_touches f args i_key (Var Local roots_key) 32 j);[exact hash_touches_sound|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(local_base_kept _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee (normal_lookup leaves) payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdM6.

Module Qc8a.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Import QdM6.
Definition outer_prices r:=leaves |+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match normal_quote (normal_lookup (outer_prices r)) (function_body guestFn_htr_new_payload_request) with Some n=>n|None=>0 end.
Definition request_fee:=segment_price requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End Qc8a.

Module Qc8b.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Import QgH QcKj.
Definition extra_tests(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma skip_test {F} args w c g fs (s:state 64 F) j :
has_word s kind_key w ->bool_decide(w=n2w c)=false ->
source_work statement_steps(dispatch args fs)s=Some j ->
exists k,source_work statement_steps(dispatch args ((c,g)::fs))s=Some k /\ k<=10+j.
Proof.
intros K D W;cbn [dispatch];rewrite source_work_unfold;cbn [work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn [ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite <-source_work_unfold,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma no_test {F} args w fs (s:state 64 F):
has_word s kind_key w -> List.forallb(differs w)fs=true ->
exists k,source_work statement_steps(dispatch args fs)s=Some k /\ k<=extra_tests fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite source_work_unfold;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(skip_test args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold extra_tests in *;cbn[List.length];lia].
Qed.

Lemma picked_test {F} args w f fs (s:state 64 F) j :
has_word s kind_key w -> pick w fs=Some f ->
source_work statement_steps(Call (Some(None,None)) f args)s=Some j ->
exists k,source_work statement_steps(dispatch args fs)s=Some k /\ k<=extra_tests fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(skip_test args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold extra_tests in *;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite source_work_unfold;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=extra_tests((c,f)::fs)+10+j);lia].
- assert(Kt:has_word t kind_key w)by(unfold has_word;rewrite(framed_sound kind_key (Call (Some(None,None)) f args) eq_refl _ _ _ E Logic.I);exact K).
destruct(no_test args w fs t Kt R)as(k&T&L);rewrite <-source_work_unfold,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=extra_tests((c,f)::fs)+10+j);unfold extra_tests in *;cbn[List.length];lia].
Qed.

Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call (Some(None,None)) f request_args.
Definition selected_price f:=normal_quote (normal_lookup leaves)(selected_call f).
Lemma picked_fine {F} w f (s:state 64 F) r t k:
pick w request_functions=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->has_word s kind_key w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work statement_steps rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(normal_quote _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(source_work_total statement_steps(selected_call f)s)as(j&J).
destruct(picked_test request_args w f request_functions s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(dispatch_picks request_args w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(normal_quote_sound _ leaf_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End Qc8b.

Module Qc8c.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.

Local Transparent guest_table guestAst.
Lemma pack_decl:decl_of (strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (function_body guestFn_pack_bytes) (Comb [One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition packed (vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=
last_word vs<=96 /\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct [ValWord p;ValWord c]) w k.
Definition pack_table:specs:=[(strlit "alloc",cost_only 100);(strlit "memcpy",bounded_move);(strlit "memzero",bounded_move)].
Lemma pack_good F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(alloc_spec F).
- exact(move_spec F _ 38 96 _ (N.le_refl _) (N.le_refl _) (memcpy_source F)).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply specs_nil.
Qed.
Lemma packed_count (n:word 64) (c:word 64): w2n n<=96 ->
wordLang.word_sh ast.Lsr (n+n2w 31)%w (w2n (n2w 5:word 64))=Some c ->
w2n c<=3 /\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr (n+n2w 31)%w 5)=Some c)in E;injection E as <-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma packed_ok F:@spec_ok F (strlit "pack_bytes") packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _ (pack_good F) pack_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,bounded_move;cbn [function_body body].
lwalk;try solve[apply X;unfold after in *;lia].
- change(w2n n<=4096);lia.
- exact(proj2(packed_count n w0 Few Sh)).
- apply R;[unfold after in *;lia|exact(proj1(packed_count n w0 Few Sh))].
Qed.
End Qc8c.

Module QctR.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.



Import QbjT Qbys.

Import Qctn QchV.
Import QLO Qbyk Qa4Y.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma log_fine F:row_fine F log_row.
Proof.
refine(row_from_spec F (strlit "ceil_log2") [(0,8)] 200 (0,3) _).
apply(body_ok F [] 12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside (0,8)(w2n n))in B;apply inside_flat in B;[|lia].
unfold guestFn_ceil_log2;cbn [function_body body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
lwalk;spend X.
match goal with |- goes _ _ (While _ _) ?l _ _ _ _ _ _=>apply(open_loop (up_state l (strlit "d") 3 30 180)) end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k (i & Le & -> & Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with |- match ?x with Some _=>_ |None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I] end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as [->|];[|lia].
apply word_test in G;cbn[word_cmp]in G;rewrite lower_iff in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as <-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
- lwalk;spend X;apply R;[unfold after in *;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QctR.

Module QdM7.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7.
Import QdD Qgw Qa2A QLO QaRb Q4m Qb0E Qbyk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work modexp_table normal_lookup length_state.

Import QbhS.
Import QctR.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left (take []) compact_tree (leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F [] (List.Forall_nil _)).
split;[apply leaf_sound|constructor;[apply log_fine|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F (strlit "merkleize") (row_spec small_args small_price (0,0)).
Proof.
apply spec_from_row.
pose proof(compact_good F)as [G T].
exact(known_ok F _ _ G T (strlit "merkleize") small_args (small_price,(0,0)) ltac:(vm_compute;reflexivity)).
Qed.
End QdM7.

Module QctS.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.

Import Qbyk QLO Qc8c QdM7.
Local Transparent guest_table guestAst.
Lemma vector_decl:decl_of (strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (function_body guestFn_htr_bytes_vector) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",cost_only 100);(strlit "heap_release",cost_only 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price (0,0));(strlit "memcpy",bounded_move);(strlit "memzero",bounded_move)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(mark_spec F).
- exact(release_spec F).
- exact(packed_ok F).
- exact(small_good F).
- exact(move_spec F _ 38 96 _ (N.le_refl _) (N.le_refl _) (memcpy_source F)).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(row_from_spec F (strlit "htr_bytes_vector") [top;(0,96);top] 2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _ (tiny_good F) vector_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside (0,96)(w2n n))in B;apply inside_flat in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,bounded_move;cbn [function_body body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in *;lia|apply R;[unfold small_price,after in *;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QdD Qgw QbhS Q4m QctR.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst (List.fold_left (take []) cuts (leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@normal_env F (normal_lookup fast_leaves).
Proof.
unfold fast_leaves;refine (proj1(plan_good F [] (List.Forall_nil _) cuts (leaves,vector_row::snd tree_state) _)).
split;[apply leaf_sound|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map (normal_lookup fast_leaves) before_lists.
End QctS.

Module Qb8J.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Import QdM5 QcKj Qc8a Qc8b.
Import QctS.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call (Some(None,None)) f request_args.
Definition selected_price f:=normal_quote (normal_lookup fast_leaves)(selected_call f).
Lemma picked_fine {F} w f (s:state 64 F) r t k:
pick w request_functions=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->has_word s kind_key w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work statement_steps rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(normal_quote _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(source_work_total statement_steps(selected_call f)s)as(j&J).
destruct(picked_test request_args w f request_functions s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(dispatch_picks request_args w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(normal_quote_sound _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w request_functions=Some f ->List.In(f,1%nat)hash_touches ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->has_word s kind_key w->Qfz.work_at s request_loop (moving_fee rg rb single_fee).
Proof.
intros P In Bound;refine(moving_work rg rb single_fee (fun u:state 64 F=>has_word u kind_key w) (fun _ H=>H) eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(dispatch_picks request_args w f _ a Ka P) in E.
refine(counted_call_moves hash_touches f request_args i_key (Var Local roots_key) 32 1 (fun u=>has_word u kind_key w) hash_touches_sound In (proj2 Qa6t.request_shape) eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold has_word;rewrite(framed_sound kind_key (counted_call f request_args i_key) ltac:(vm_compute;reflexivity) _ _ _ G Logic.I);exact Kb|].
refine(local_base_kept _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=moving_fee rg rb single_fee.
Lemma request_loop_work {F}:@fine_budget F statement_steps request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic (unlisted s))as[U|U].
- refine(N.le_trans _ _ _ (no_kind_work s M U r t k E G W) _);vm_compute;discriminate.
- apply not_all_ex_not in U as(w & Not).
assert(K:has_word s kind_key w)by(apply NNPP;intro No;apply Not;contradiction).
unfold request_functions in Not;cbn [List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind (n2w 0) (strlit "htr_deposit") eq_refl deposit_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind (n2w 1) (strlit "htr_wdreq") eq_refl wdreq_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind (n2w 2) (strlit "htr_cons") eq_refl cons_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind (n2w 3) (strlit "htr_bdep") eq_refl bdep_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind (n2w 4) (strlit "htr_bexit") eq_refl bexit_touch _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn [fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using (fun _ _=>Some dispatch_loop_cost) (normal_lookup leaves) request_list with Some n=>n|None=>0 end.
Lemma list_work {F}:@fine_budget F statement_steps request_list list_fee.
Proof.
refine(normal_quote_using_sound (fun _ _=>Some dispatch_loop_cost) _ leaf_sound _ _ _ _).
- repeat split;intros price [= <-] s r t k M E G W;exact(N.le_trans _ _ _ (request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves |+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match normal_quote (normal_lookup request_prices) requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@fine_budget F statement_steps requests total_requests.
Proof. refine(normal_quote_sound _ (put_body_bound _ _ _ _ _ _ leaf_sound request_decl list_work) _ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End Qb8J.

Module Qb1p.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Import QctS.
Definition leaf_loop_fee (g:exp 64)(b:prog 64):option N:=option_map (moving_fee g b)(normal_quote (normal_lookup fast_leaves) b).
Lemma root_loop {F} g f args j price:List.In (f,j) hash_touches ->List.nth_error args j=Some scan_address ->
leaf_loop_fee g (counted_call f args i_key)=Some price ->
@fine_budget F statement_steps (While g (counted_call f args i_key)) (statement_steps (While g (counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(normal_quote _ _)as[n|]eqn:Q;[|discriminate].
intros [= <-] s r t k M E G W;refine(N.le_trans _ _ _ (moving_work g (counted_call f args i_key) n (fun _:state 64 F=>True) (fun _ _=>Logic.I) eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(normal_quote_sound _ fast_sound _ _ Q a x y i Ma).
- apply(counted_call_moves hash_touches f args i_key (Var Local roots_key) 32 j);[exact hash_touches_sound|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(local_base_kept _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee (normal_lookup fast_leaves) payload with Some n=>n|None=>0 end.
Print payload_fee.
End Qb1p.

Module QdM8.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Definition rb:=dispatch request_args request_functions.
Definition rg:=loop_guard request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,has_word s kind_key w->List.forallb(differs w) request_functions=true.
Lemma skipped {F}(s:state 64 F) i:unlisted s ->has_word s i_key i ->
evaluate(rb,s)=(None,set_var i_key (ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue /\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)kind_key)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(dispatch_rest request_args w _ s H (U w H));unfold step_i;rewrite evaluate_eqn;cbn [evaluate_body];rewrite(increment_eval _ _ _ (n2w 1) I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn [request_functions dispatch];rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn [evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F) j:=mapped s /\unlisted s /\j<=dimword 64 /\
(forall i,has_word s i_key i ->dimword 64-signed_index i<=j).
Eval vm_compute in segment_base rb.
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qfz.work_at s request_loop (statement_steps request_loop+(statement_steps request_loop+118)*dimword 64).
Proof.
intros M U r t k E Good W;refine(ranked_fine_work statement_steps rg rb no_kind_inv 118 _ (dimword 64) s r t _ E Good k W).
- intros a j v z y (Ma & A & Cap & Rank) G Nz Tick Step NT.
destruct(signed_guard_taken a i_key (Var Local (strlit "n")) v G Nz)as(i & I & Low).
change(signed_index i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x & u & No & NC & Same)].
+ rewrite Yes in Step;injection Step as <- <-;split.
* intros h P;pose proof(source_segment_bound rb (dec_clock a) h ltac:(vm_compute;reflexivity) (proj1 Ma) P)as B;rewrite Yes in B;cbn [snd clock set_var set_locals]in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
* exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold has_word in Hw;cbn [set_var set_locals locals] in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold has_word in Hw;cbn [set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as <-.
rewrite(signed_index_step i 1 (dimword 64-1) Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+ rewrite No in Step;injection Step as <- <-;split.
* intros h P;pose proof(source_segment_bound rb (dec_clock a) h ltac:(vm_compute;reflexivity) (proj1 Ma) P)as B;rewrite No in B;cbn [snd]in B;rewrite Same in B;assert(D:segment_base rb<=118)by(vm_compute;discriminate);lia.
* destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdM8.

Module QdM9.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7.
Import QdD Qgw Qa2A QLO QaRb Q4m Qb0E Qbyk.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work modexp_table length_state.

Import QbhS.
Import QctR.

Definition economical:=leaves |+ (strlit "memzero",QbKF.zero) |+ (strlit "memcpy",QbKF.copy).
Lemma economical_ok {F}:@normal_env F (normal_lookup economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,normal_lookup in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct (decide _) as [A|C].
- subst f;injection Lookup as <-;exact(QbKF.copy_bound F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct (decide _) as [A|Z].
+ subst f;injection Lookup as <-;exact(QbKF.zero_bound F ps p sh Decl).
+ exact(leaf_sound _ _ _ _ _ Decl Lookup).
Qed.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left (take []) compact_tree (economical,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F [] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[apply log_fine|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Eval vm_compute in match snd tree_state with (_,(_, (x,_)))::_=>x|_=>0 end.
Print small_price.
Lemma small_good F:@spec_ok F (strlit "merkleize") (row_spec small_args small_price (0,0)).
Proof.
apply spec_from_row.
pose proof(compact_good F)as [G T].
exact(known_ok F _ _ G T (strlit "merkleize") small_args (small_price,(0,0)) ltac:(vm_compute;reflexivity)).
Qed.
End QdM9.

Module Qc8d.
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
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx QH7 Q0S Q0H Qji.
Import QacH Qain QaHL QaM4 Qa1e Qa2u QaV1 QaSa Qa3E.
Import QasI QaVa Qa7H.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst source_work.
Import Qbo5 QbjT.

Import Qbyr.

Import QbKC QbKD QbKE.
Import QbPo Qbys.


Import QbUY QbPp QbUZ QbU0 Q71.

Import Qbyk QLO Qc8c QdM9.
Local Transparent guest_table guestAst.
Lemma vector_decl:decl_of (strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (function_body guestFn_htr_bytes_vector) One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",cost_only 100);(strlit "heap_release",cost_only 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price (0,0));(strlit "memcpy",bounded_move);(strlit "memzero",bounded_move)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(mark_spec F).
- exact(release_spec F).
- exact(packed_ok F).
- exact(small_good F).
- exact(move_spec F _ 38 96 _ (N.le_refl _) (N.le_refl _) (memcpy_source F)).
- exact(move_spec F _ 36 65 _ ltac:(discriminate) ltac:(discriminate) (memzero_spec F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(315910500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(row_from_spec F (strlit "htr_bytes_vector") [top;(0,96);top] 315910500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _ (tiny_good F) vector_decl eq_refl).
intros vs w kx kr Sh (Few & X & R).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside (0,96)(w2n n))in B;apply inside_flat in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,bounded_move;cbn [function_body body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in *;lia|apply R;[unfold small_price,after in *;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QdD Qgw QbhS Q4m QctR.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst (List.fold_left (take []) cuts (economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@normal_env F (normal_lookup fast_leaves).
Proof.
unfold fast_leaves;refine (proj1(plan_good F [] (List.Forall_nil _) cuts (economical,vector_row::snd tree_state) _)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map (normal_lookup fast_leaves) before_lists.
End Qc8d.

Module QdNa.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Import QdM8 QcKj Qc8a Qc8b.
Import Qc8d.
Definition single_fee:N:=2700000000000.
Definition selected_call f:prog 64:=Call (Some(None,None)) f request_args.
Definition selected_price f:=normal_quote (normal_lookup fast_leaves)(selected_call f).
Lemma picked_fine {F} w f (s:state 64 F) r t k:
pick w request_functions=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->has_word s kind_key w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work statement_steps rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(normal_quote _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(source_work_total statement_steps(selected_call f)s)as(j&J).
destruct(picked_test request_args w f request_functions s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(dispatch_picks request_args w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(normal_quote_sound _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w request_functions=Some f ->List.In(f,1%nat)hash_touches ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->has_word s kind_key w->Qfz.work_at s request_loop (moving_fee rg rb single_fee).
Proof.
intros P In Bound;refine(moving_work rg rb single_fee (fun u:state 64 F=>has_word u kind_key w) (fun _ H=>H) eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(dispatch_picks request_args w f _ a Ka P) in E.
refine(counted_call_moves hash_touches f request_args i_key (Var Local roots_key) 32 1 (fun u=>has_word u kind_key w) hash_touches_sound In (proj2 Qa6t.request_shape) eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold has_word;rewrite(framed_sound kind_key (counted_call f request_args i_key) ltac:(vm_compute;reflexivity) _ _ _ G Logic.I);exact Kb|].
refine(local_base_kept _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=moving_fee rg rb single_fee.
Lemma request_loop_work {F}:@fine_budget F statement_steps request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic (unlisted s))as[U|U].
- refine(N.le_trans _ _ _ (no_kind_work s M U r t k E G W) _);vm_compute;discriminate.
- apply not_all_ex_not in U as(w & Not).
assert(K:has_word s kind_key w)by(apply NNPP;intro No;apply Not;contradiction).
unfold request_functions in Not;cbn [List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind (n2w 0) (strlit "htr_deposit") eq_refl deposit_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind (n2w 1) (strlit "htr_wdreq") eq_refl wdreq_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind (n2w 2) (strlit "htr_cons") eq_refl cons_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind (n2w 3) (strlit "htr_bdep") eq_refl bdep_touch _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind (n2w 4) (strlit "htr_bexit") eq_refl bexit_touch _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn [fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using (fun _ _=>Some dispatch_loop_cost) (normal_lookup leaves) request_list with Some n=>n|None=>0 end.
Lemma list_work {F}:@fine_budget F statement_steps request_list list_fee.
Proof.
refine(normal_quote_using_sound (fun _ _=>Some dispatch_loop_cost) _ leaf_sound _ _ _ _).
- repeat split;intros price [= <-] s r t k M E G W;exact(N.le_trans _ _ _ (request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves |+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match normal_quote (normal_lookup request_prices) requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@fine_budget F statement_steps requests total_requests.
Proof. refine(normal_quote_sound _ (put_body_bound _ _ _ _ _ _ leaf_sound request_decl list_work) _ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QdNa.

Module Qcie.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

 
Import QkZ Qg6 Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.
Import Qb1p.
Import Qb8J.
Definition outer_prices r:=leaves |+ (strlit "htr_payload",Qb1p.payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match normal_quote (normal_lookup (outer_prices r)) (function_body guestFn_htr_new_payload_request) with Some n=>n|None=>0 end.
Definition payload_merkle:=Eval vm_compute in merkle_cost total_requests.





Print payload_merkle.
End Qcie.

Module QcKk.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QkZ Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.

Import Qb8J.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.

Import QaM1 QJ Qaa Qay Qae QeU Qxa Qvr Qa4W QbKt Qdv Qcie Qb1p.

Import QLO.
 
Definition heaped (G:list (panSem.v 64) ->Prop) (n:N) (P:list (panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs /\heap_word w /\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->kr v w' k.
Definition held (G:list (panSem.v 64) ->Prop) (n:N) (P:list (panSem.v 64) ->panSem.v 64 ->Prop):spec:=fun vs w kx kr=>
G vs /\heap_word w /\(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->P vs v ->heap_word w' ->space w'<=space w ->kr v w' k.
Lemma held_ok F f ps body sh G n P:FLOOKUP guest_table f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f (heaped G n P) ->@spec_ok F f (held G n P).
Proof.
intros D Fl H ps' body' sh' D' s w vs kx kr M W L Sh (Gv & Hw & Hx & Hr) r t k E Nt K.
pose proof(H ps' body' sh' D' s w vs (fun k=>k<=n) (fun v _ k=>k<=n /\P vs v) M W L Sh (conj Gv (conj Hw (conj (fun _ h=>h) (fun v _ k a b=>conj a b)))) r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' & W' & Le & Pv);exists w';split;[exact W'|].
rewrite D in D';injection D' as <- <- <-.
destruct(floor_room body s t _ Fl M (proj2(heap_is s w W)Hw) E eq_refl)as(Rm & Ht).
apply Hr;[exact Le|exact Pv|exact(proj1(heap_is t _ W')Ht)|rewrite <-(space_is t _ W'),<-(space_is s w W);exact Rm].
Qed.
 
Definition taken_paid:spec:=fun vs w kx kr=>match vs with [panSem.Val(Word n)]=>
(forall k,k<=100 ->kx k) /\heap_word w /\forall v w' k,k<=100 ->heap_word w' ->space w'+w2n n<=space w ->kr v w' k|_=>False end.
Lemma taken_paid_ok F:@spec_ok F (strlit "alloc") taken_paid.
Proof.
intros ps body sh D s w vs kx kr M W L Sh H r t k E Nt K.
destruct vs as[|[[n]|?|? ?][|? ?]];cbn [taken_paid] in H;try contradiction;destruct H as(Hx & Hw & Hr).
pose proof(alloc_spec F ps body sh D s w _ (fun k=>k<=100)(fun _ _ k=>k<=100) M W L Sh (conj (fun _ h=>h)(fun _ _ _ h _=>h)) r t k E Nt K)as C.
pose proof(taken_heap_ok F ps body sh D s w [ValWord n] (fun _=>True)(fun _ w' _=>heap_word w' /\space w'+w2n n<=space w) M W L Sh
(conj (fun _=>Logic.I)(conj Hw (fun _ _ _ a b=>conj a b))) r t k E Nt K)as T.
destruct r as[[]|];try exact(Hx k C);destruct C as(w1 & _ & C),T as(w' & W' & T1 & T2);exists w';split;[exact W'|exact(Hr _ _ _ C T1 T2)].
Qed.
Lemma space_cap w:space w<=2952790018.
Proof.
assert(Lim:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
unfold space;rewrite Lim;destruct(wg w _)as[[[p]| |]|];try lia;destruct(w2n p<=?2952790016);lia.
Qed.
 
Lemma ceil_lookup:FLOOKUP guest_table (strlit "ceil_log2")=Some([(strlit "n",One)],(function_body guestFn_ceil_log2,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma max_lookup:FLOOKUP guest_table (strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)).
Proof. vm_compute;reflexivity. Qed.
Definition top_bits:N:=28.
Definition modest (vs:list (panSem.v 64)):Prop:=match vs with [panSem.Val(Word n)]=>w2n n<=2^top_bits|_=>False end.
Definition log_of (vs:list (panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with [panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=top_bits /\w2n n<=2^w2n d|_,_=>False end.
Lemma one_shifted (d:N) (r:word 64):d<64 ->wordLang.word_sh ast.Lsl (n2w 1) d=Some r ->w2n r=2^d.
Proof.
intros Ld H;unfold wordLang.word_sh in H;destruct(andb (negb _) _);[discriminate H|];injection H as <-.
rewrite lsl_value by exact Ld;change(w2n (n2w 1:word 64)) with 1;rewrite N.mul_1_l;apply N.mod_small.
change wrap with(2^64);apply N.pow_lt_mono_r;lia.
Qed.
Theorem ceil_heaped F:@spec_ok F (strlit "ceil_log2") (heaped modest 1000 log_of).
Proof.
apply(body_ok F [] 10 _ _ _ _ _ (specs_nil) ceil_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,top_bits in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(open_loop (fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28 /\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n (n2w 0:word 64)) with 0;unfold after;lia].
- intros l w1 a (d & -> & Ld & La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(one_shifted (w2n d) r ltac:(lia) R)as V1;split;intro G1.
+ apply word_test in G1;cbn [word_cmp] in G1;rewrite lower_iff in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec (w2n d) 28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite add_small by(unfold wrap;lia);unfold after;lia].
+ apply word_test_not in G1;cbn [word_cmp] in G1;rewrite lower_iff in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold log_of,top_bits;split;assumption].
Qed.
Definition one_of (vs:list (panSem.v 64)) (v:panSem.v 64):Prop:=match vs with [a;b]=>v=a \/v=b|_=>False end.
Theorem max_heaped F:@spec_ok F (strlit "max") (heaped (fun _=>True) 100 one_of).
Proof.
apply(body_ok F [] 10 _ _ _ _ _ (specs_nil) max_lookup eq_refl);intros vs w kx kr Sh (_ & Hw & Hx & Hr).
destruct vs as [|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;open_step;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|unfold one_of;auto].
Qed.
Lemma mark_heaped F:@spec_ok F (strlit "heap_mark") (heaped (fun _=>True) 100 (fun _ _=>True)).
Proof.
intros ps body sh D s w vs kx kr M W L Sh (_ & _ & Hx & Hr);exact(mark_spec F ps body sh D s w vs kx kr M W L Sh (conj Hx (fun v w' k a _=>Hr v w' k a Logic.I))).
Qed.
Lemma mark_lookup:exists ps sh,FLOOKUP guest_table (strlit "heap_mark")=Some(ps,(function_body guestFn_heap_mark,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem ceil_held F:@spec_ok F (strlit "ceil_log2") (held modest 1000 log_of).
Proof. exact(held_ok F _ _ _ _ _ _ _ ceil_lookup ltac:(vm_compute;reflexivity) (ceil_heaped F)). Qed.
Theorem max_held F:@spec_ok F (strlit "max") (held (fun _=>True) 100 one_of).
Proof. exact(held_ok F _ _ _ _ _ _ _ max_lookup ltac:(vm_compute;reflexivity) (max_heaped F)). Qed.
Theorem mark_held F:@spec_ok F (strlit "heap_mark") (held (fun _=>True) 100 (fun _ _=>True)).
Proof. destruct mark_lookup as(ps & sh & D);exact(held_ok F _ _ _ _ _ _ _ D ltac:(vm_compute;reflexivity) (mark_heaped F)). Qed.
End QcKk.

Module Qc8e.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QkZ Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.

Import Qb8J.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.

Import QaM1 QJ Qaa Qay Qae QeU Qxa Qvr Qa4W QbKt Qdv Qcie Qb1p.
Import QLO QcKk.

 
Definition pair_cost:N:=13580.
Lemma flat_ok F f n ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->normal_lookup QctS.fast_leaves f=Some n ->@spec_ok F f (cost_only n).
Proof. intros D Q;exact(cost_only_ok F _ _ _ _ _ D (QctS.fast_sound _ _ _ _ _ D Q)). Qed.
Ltac flat:=eapply flat_ok;vm_compute;reflexivity.
Definition tree_table:specs:=[(strlit "ceil_log2",held modest 1000 log_of);(strlit "max",held (fun _=>True) 100 one_of);(strlit "heap_mark",held (fun _=>True) 100 (fun _ _=>True));
(strlit "alloc",taken_paid);(strlit "memcpy",guarded Q0S.fits copy_price source_in);(strlit "memzero",guarded Q0S.fits clear_steps (fun _ _=>True));(strlit "sha256_pair",cost_only pair_cost);(strlit "heap_release",cost_only 5)].
Lemma pair_flat F:@spec_ok F (strlit "sha256_pair") (cost_only pair_cost).
Proof. flat. Qed.
Lemma release_flat F:@spec_ok F (strlit "heap_release") (cost_only 5).
Proof. flat. Qed.
Lemma tree_table_ok F:@specs_ok F tree_table.
Proof.
unfold tree_table;repeat(apply specs_cons;[|]);[exact(ceil_held F)|exact(max_held F)|exact(mark_held F)|exact(taken_paid_ok F)|exact(memcpy_source F)|exact(memzero_spec F)|exact(pair_flat F)|exact(release_flat F)|exact specs_nil].
Qed.
Lemma tree_lookup:FLOOKUP guest_table (strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(function_body guestFn_merkleize,One)).
Proof. vm_compute;reflexivity. Qed.
Definition row_leaves (vs:list (panSem.v 64)):Prop:=match vs with [_;panSem.Val(Word n);panSem.Val(Word l);_]=>w2n n<=2^28 /\w2n l<=2^28|_=>False end.
Definition tree_fee:N:=1360000000000.
 
Lemma times_32 (a:word 64):w2n a<=2^28 ->w2n (a*n2w 32)%w=32*w2n a.
Proof.
intro H;change(2^28)with 268435456 in H;unfold word_mul;rewrite w2n_n2w;change(w2n (n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616.
rewrite N.mod_small by lia;lia.
Qed.
Lemma half_value (c:word 64) r:wordLang.word_sh ast.Lsr c 1=Some r ->w2n r=w2n c/2.
Proof.
intro H;unfold wordLang.word_sh in H;change(andb (negb (bool_decide(1=0))) false)with false in H;injection H as <-.
rewrite w2n_lsr;reflexivity.
Qed.
Lemma less_small (a b:word 64):w2n a<=2^28 ->w2n b<=2^28 ->word_cmp Less a b=(w2n a<?w2n b).
Proof.
intros A B;change(2^28)with 268435456 in *;rewrite <-(n2w_w2n a),<-(n2w_w2n b) at 1.
apply small_less;change(2^63)with 9223372036854775808;lia.
Qed.
Lemma scan_most b r x y:x<=y ->scan_steps b r x<=b+r*(y/8+7).
Proof.
intro H;unfold scan_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono;[apply N.Div0.div_le_mono;exact H|pose proof(N.mod_lt x 8 ltac:(discriminate));lia].
Qed.
Ltac show:=match goal with |- ?g=>idtac "GOAL:" g end.
Ltac shown:=idtac "=====";repeat match goal with H:?t |- _=>match type of t with Prop=>idtac H ":" t;clear H end end;show.
Definition small_copy:N:=Eval vm_compute in scan_steps 38 96 32.
Lemma short_price a b:copy_price [a;b;panSem.Val (Word (n2w 32))]=small_copy.
Proof. vm_compute;reflexivity. Qed.
Ltac short:=try match goal with |- Q0S.fits [_;_;panSem.Val (Word (n2w 32))]=>vm_compute;reflexivity end;
rewrite ?short_price in *;unfold small_copy in *.
 
Lemma tree_sizes (n d s:word 64) a b:log_of [panSem.Val (Word n)] (panSem.Val (Word d)) ->wordLang.word_sh ast.Lsl (n2w 1) (w2n d)=Some s ->
space a+w2n (s*n2w 32)%w<=space b ->w2n d<=28 /\w2n n<=w2n s /\1<=w2n s<=92274688 /\w2n (n*n2w 32)%w=32*w2n n /\w2n ((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld & Ln) Sh Sp;unfold top_bits in Ld;pose proof(one_shifted (w2n d) s ltac:(lia) Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite times_32 in Sp by exact Up;pose proof(space_cap b);pose proof(space_cap a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2 (w2n d) ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite <-V in Ln;change(2^28)with 268435456 in *.
split;[exact Ld|split;[exact Ln|split;[lia|split]]].
- apply times_32;change(2^28)with 268435456;lia.
- rewrite times_32;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac sizes:=match goal with L:log_of [panSem.Val (Word ?n)] (panSem.Val (Word ?d)),S:wordLang.word_sh ast.Lsl (n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n (?s*n2w 32)%w<=space ?b |- _=>
destruct(tree_sizes n d s a b L S T)as(?Ld & ?Ln & (?Sl & ?Sh) & ?Vn & ?Vr) end.
Lemma copy_most a b (x:word 64):w2n x<=2952790016 ->copy_price [a;b;panSem.Val (Word x)]<=35433480902.
Proof. intro H;exact(scan_most 38 96 (w2n x) 2952790016 H). Qed.
Lemma clear_most a (x:word 64):w2n x<=2952790016 ->clear_steps [a;panSem.Val (Word x)]<=23991419371.
Proof. intro H;exact(scan_most 36 65 (w2n x) 2952790016 H). Qed.
Ltac bulk:=repeat match goal with
| H:?k<=copy_price [?a;?b;panSem.Val (Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H (copy_most a b x ltac:(lia)));clear H
| H:?k<=clear_steps [?a;panSem.Val (Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H (clear_most a x ltac:(lia)));clear H end.
Ltac open_specs:=unfold held,taken_paid,guarded,priced,cost_only.
Ltac twalk:=repeat first[progress walk|progress open_specs].
Theorem tree_heaped F:@spec_ok F (strlit "merkleize") (heaped row_leaves tree_fee (fun _ _=>True)).
Proof.
apply(body_ok F tree_table 40 _ _ _ _ _ (tree_table_ok F) tree_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as(Gn & Gl).
unfold guestFn_merkleize;open_step;unfold tree_table;twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,tree_fee in *;lia].
all:try solve[apply Hr;[unfold after,tree_fee in *;lia|exact Logic.I]].
all:sizes.
all:try solve[unfold Q0S.fits,last_word;cbn [List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,tree_fee in *;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with |- goes _ _ _ (_::?base) _ _ _ _ _ _=>apply(open_loop (fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base /\1<=w2n cur<=w2n w4 /\a+14000*w2n cur<=59426000000+14000*w2n w4)) end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a (cur & -> & Cu & Ac);reduce;split;[apply Hx;unfold after,tree_fee;lia|split;intro Gc].
- apply word_test in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h |- _=>pose proof(half_value _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf /\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod (w2n cur) 2 ltac:(discriminate));pose proof(N.mod_lt (w2n cur) 2 ltac:(discriminate));lia).
match goal with |- goes _ _ _ (_::?base) _ ?a0 _ _ _ _=>set(st:=a0);apply(open_loop (fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base /\w2n j<=w2n hf /\a<=st+13700*w2n j)) end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2 (j & -> & Lj & Aj);reduce;split;[apply Hx;unfold after,tree_fee;lia|split;intro Gj].
+ apply word_test in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold pair_cost in *;try solve[apply Hx;unfold after,tree_fee in *;lia].
eexists;split;[reflexivity|rewrite add_small by(unfold wrap;lia);unfold after;lia].
+ apply word_test_not in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=1351272000000)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,tree_fee in *;lia].
match goal with |- goes _ _ _ (_::?base) _ _ _ _ _ _=>apply(open_loop (fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base /\w2n d<=28 /\a<=1351272000100+13800*w2n d)) end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2 (d & -> & Lj & Aj);reduce;split;[apply Hx;unfold after,tree_fee;lia|split;intro Gj].
+ apply word_test in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold pair_cost in *;try solve[apply Hx;unfold after,tree_fee in *;lia].
eexists;split;[reflexivity|rewrite add_small by(unfold wrap;lia);unfold after;lia].
+ twalk;short;try solve[apply Hx;unfold after,tree_fee in *;lia].
all:apply Hr;[unfold after,tree_fee in *;lia|exact Logic.I].
Qed.
Theorem tree_held F:@spec_ok F (strlit "merkleize") (held row_leaves tree_fee (fun _ _=>True)).
Proof. exact(held_ok F _ _ _ _ _ _ _ tree_lookup ltac:(vm_compute;reflexivity) (tree_heaped F)). Qed.
End Qc8e.

Module QdNb.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QkZ Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.

Import Qb8J.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.

Import QaM1 QJ Qaa Qay Qae QeU Qxa Qvr Qa4W QbKt Qdv Qcie Qb1p.
Import QLO QcKk Qc8e.

 
Definition few:N:=92274688.
Definition few_chunks (vs:list (panSem.v 64)):Prop:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n<=few|_=>False end.
Definition progress_table:specs:=[(strlit "heap_mark",held (fun _=>True) 100 (fun _ _=>True));(strlit "alloc",taken_paid);(strlit "merkleize",held row_leaves tree_fee (fun _ _=>True));
(strlit "memcpy",guarded Q0S.fits copy_price source_in);(strlit "memzero",guarded Q0S.fits clear_steps (fun _ _=>True));(strlit "sha256_pair",cost_only pair_cost);(strlit "heap_release",cost_only 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(mark_held F)|exact(taken_paid_ok F)|exact(tree_held F)|exact(memcpy_source F)|exact(memzero_spec F)|exact(pair_flat F)|exact(release_flat F)|exact specs_nil].
Qed.
Lemma progress_lookup:FLOOKUP guest_table (strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_merkleize_progressive,One)).
Proof. vm_compute;reflexivity. Qed.
Definition progress_fee:N:=20410000000000.
Lemma four_shift (c:word 64) r:w2n c<=2^28 ->wordLang.word_sh ast.Lsl c 2=Some r ->w2n r=4*w2n c.
Proof.
intros L H;change(2^28)with 268435456 in L;unfold wordLang.word_sh in H;destruct(andb (negb _) _);[discriminate H|];injection H as <-.
rewrite lsl_value by lia;change(2^2)with 4;rewrite N.mod_small by(unfold wrap;lia);lia.
Qed.
Lemma short_clear a:clear_steps [a;panSem.Val (Word (n2w 32))]=296.
Proof. vm_compute;reflexivity. Qed.
Ltac brief:=short;rewrite ?short_clear in *;try match goal with |- Q0S.fits [_;panSem.Val (Word (n2w 32))]=>vm_compute;reflexivity end.
 
Definition rounds_at (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists (k:N) (off size kw:word 64),
l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base /\k<=15 /\w2n kw=k /\w2n size=4^k /\3*w2n off+1=4^k /\heap_word w /\a<=h+(tree_fee+300)*k.
Theorem progress_heaped F:@spec_ok F (strlit "merkleize_progressive") (heaped few_chunks progress_fee (fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _ (progress_table_ok F) progress_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold few_chunks,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in *;lia].
match goal with |- goes _ _ _ (_::_::_::?base) _ _ _ _ _ _=>apply(open_loop (rounds_at base 1000)) end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after,tree_fee;lia]. }
intros l' u a (r0 & off & size & kw & -> & Lk & Vk & Vs & Vo & Hu & Ak);reduce;split;[apply Hx;unfold after,tree_fee,progress_fee in *;lia|split;intro Gc].
- apply word_test in Gc;cbn [word_cmp] in Gc;rewrite lower_iff in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n (n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
twalk;try assumption;unfold row_leaves,tree_fee in *;try solve[apply Hx;unfold after,progress_fee in *;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r |- _=>pose proof(four_shift _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite add_small by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after,tree_fee;lia|shown;fail].
- clear Gc;assert(Ak':a<=20400000006000)by(unfold tree_fee in Ak;lia);clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in *;lia].
match goal with |- goes _ _ _ ((_,_)::(_,_)::(_,_)::?base) _ _ _ _ _ _=>apply(open_loop (fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base /\w2n c<=15 /\a2+13700*w2n c<=20400000007000+13700*15)) end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2 (c & -> & Lc & Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+ apply word_test in Gj;cbn [word_cmp] in Gj;
assert(Pc:1<=w2n c)by(destruct(N.eq_dec (w2n c) 0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite <-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold pair_cost in *;try solve[apply Hx;unfold after,progress_fee in *;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+ twalk;brief;try solve[apply Hx;unfold after,progress_fee in *;lia].
all:apply Hr;[unfold after,progress_fee in *;lia|exact Logic.I].
Qed.
 
Lemma mix_flat F:@spec_ok F (strlit "mix_in_length") (cost_only 2590459791455).
Proof. flat. Qed.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped few_chunks progress_fee (fun _ _=>True));(strlit "mix_in_length",cost_only 2590459791455)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(mix_flat F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP guest_table (strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=23000459792000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F (strlit "htr_plist_chunks") (heaped few_chunks list_fee (fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _ (list_table_ok F) list_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold few_chunks in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in *;try solve[apply Hx;unfold after,list_fee in *;lia].
all:apply Hr;[unfold after,list_fee in *;lia|exact Logic.I].
Qed.
 
Definition packed_few (_:list (panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct [panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few|_=>False end.
Lemma copy_flat F:@spec_ok F (strlit "memcpy") (cost_only 3825909825638).
Proof. flat. Qed.
Lemma clear_flat F:@spec_ok F (strlit "memzero") (cost_only 2590459777786).
Proof. flat. Qed.
Definition pack_table:specs:=[(strlit "alloc",taken_paid);(strlit "memcpy",cost_only 3825909825638);(strlit "memzero",cost_only 2590459777786)].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(taken_paid_ok F)|exact(copy_flat F)|exact(clear_flat F)|exact specs_nil]. Qed.
Lemma pack_lookup:FLOOKUP guest_table (strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_pack_bytes,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition pack_fee:N:=6416369604000.
Lemma chunk_count (c:word 64) r a b:wordLang.word_sh ast.Lsr c 5=Some r ->space a+w2n (r*n2w 32)%w<=space b ->w2n r<=few.
Proof.
intros H Sp;unfold wordLang.word_sh in H;destruct(andb (negb _) _);[discriminate H|];injection H as <-.
pose proof(space_cap b);pose proof(space_cap a);unfold few.
set(r:=word_lsr c 5) in *;assert(V:w2n r=w2n c/32)by(unfold r;rewrite w2n_lsr;reflexivity).
pose proof(below_wrap c)as Bc;change wrap with 18446744073709551616 in Bc.
pose proof(N.div_mod (w2n c) 32 ltac:(discriminate))as Dm.
assert(E:w2n (r*n2w 32)%w=32*w2n r).
{ unfold word_mul;rewrite w2n_n2w;change(w2n (n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia. }
lia.
Qed.
Theorem pack_heaped F:@spec_ok F (strlit "pack_bytes") (heaped (fun _=>True) pack_fee packed_few).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _ (pack_table_ok F) pack_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try solve[apply Hx;unfold after,pack_fee in *;lia].
all:apply Hr;[unfold after,pack_fee in *;lia|unfold packed_few,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F (strlit "pack_bytes") (held (fun _=>True) pack_fee packed_few).
Proof. exact(held_ok F _ _ _ _ _ _ _ pack_lookup ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
 
Definition bytes_table:specs:=[(strlit "heap_mark",held (fun _=>True) 100 (fun _ _=>True));(strlit "pack_bytes",held (fun _=>True) pack_fee packed_few);
(strlit "htr_plist_chunks",heaped few_chunks list_fee (fun _ _=>True));(strlit "heap_release",cost_only 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(mark_held F)|exact(pack_held F)|exact(list_heaped F)|exact(release_flat F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP guest_table (strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=29416829397000.
Theorem bytes_heaped F:@spec_ok F (strlit "htr_pbytes") (heaped (fun _=>True) bytes_fee (fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _ (bytes_table_ok F) bytes_lookup eq_refl);intros vs w kx kr Sh (G & Hw & Hx & Hr).
destruct vs as [|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in *;try solve[apply Hx;unfold after,bytes_fee in *;lia].
all:first[apply Hr;[unfold after,bytes_fee in *;lia|exact Logic.I]|idtac].
all:match goal with H:packed_few _ (panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
End QdNb.

Module QdNc.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QkZ Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbhS QbrN.

Import Qb8J.
Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.

Import QaM1 QJ Qaa Qay Qae QeU Qxa Qvr Qa4W QbKt Qdv Qcie Qb1p.
Import QLO QcKk Qc8e QdNb.

 
 
Definition soft (n:N):spec:=fun vs w kx kr=>(forall k,k<=n ->kx k) /\forall v w' k,k<=n ->(heap_word w ->heap_word w') ->kr v w' k.
Lemma soft_ok F f ps body sh n:FLOOKUP guest_table f=Some(ps,(body,sh)) ->floor_ok body=true ->@spec_ok F f (cost_only n) ->@spec_ok F f (soft n).
Proof.
intros D Fl C ps' body' sh' D' s w vs kx kr M W L Sh (Hx & Hr) r t k E Nt K.
pose proof(C ps' body' sh' D' s w vs (fun k=>k<=n)(fun _ _ k=>k<=n) M W L Sh (conj (fun _ h=>h)(fun _ _ _ h _=>h)) r t k E Nt K)as Q.
destruct r as[[]|];try exact(Hx k Q);destruct Q as(w' & W' & Le);exists w';split;[exact W'|apply Hr;[exact Le|]].
rewrite D in D';injection D' as <- <- <-;intro Hw.
exact(proj1(heap_is t _ W')(proj2(floor_room body s t _ Fl M (proj2(heap_is s w W)Hw) E eq_refl))).
Qed.
Ltac soften:=eapply soft_ok;[vm_compute;reflexivity|vm_compute;reflexivity|flat].




















 
Definition tx_hashes:prog 64:=site tx_path payload.
Definition wd_hashes:prog 64:=site wd_path payload.
Definition loop_part (p:prog 64):prog 64:=match p with While _ b=>b|_=>panLang.Skip end.
Definition round_fee:N:=29416829397100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped (fun _=>True) bytes_fee (fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F (s:state 64 F):mapped s ->has_heap s ->Qfz.work_at s (loop_part tx_hashes) round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s [] _ (round_table_ok F) M (env_nil s) _).
intros w W;pose proof(proj1(heap_is s w W)H)as Hw.
let v:=eval vm_compute in (loop_part tx_hashes) in change(loop_part tx_hashes)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in *;unfold after in *;try lia.
Qed.
Definition tx_fee:N:=Eval vm_compute in moving_fee (loop_guard tx_hashes) (loop_part tx_hashes) round_fee.
Lemma tx_hashes_priced F (s:state 64 F):mapped s ->has_heap s ->Qfz.work_at s tx_hashes tx_fee.
Proof.
intros M H;destruct payload_loops as(L1 & A1 & _).
assert(Sh:tx_hashes=While (loop_guard tx_hashes) (loop_part tx_hashes))by(vm_compute;reflexivity).
assert(Bd:loop_part tx_hashes=counted_call (strlit "htr_pbytes") (loop_args tx_hashes) i_key)by(vm_compute;reflexivity).
change tx_fee with (moving_fee (loop_guard tx_hashes) (loop_part tx_hashes) round_fee).
rewrite Sh at 1;refine(moving_work _ _ round_fee has_heap (fun _ h=>h) _ (fun u Mu Hu=>round_priced F u Mu Hu) _ s M H).
- vm_compute;reflexivity.
- rewrite Bd;apply(counted_call_moves hash_touches (strlit "htr_pbytes") _ i_key (Var Local roots_key) 32 2);[exact hash_touches_sound|exact pbytes_touch|exact A1|reflexivity|].
intros a z Ma Ha Run;split.
+ rewrite <-Bd in Run;exact(proj2(floor_room (loop_part tx_hashes) a z None ltac:(vm_compute;reflexivity) Ma Ha Run eq_refl)).
+ refine(local_base_kept _ _ _ _ _ _ _ Run);vm_compute;reflexivity.
Qed.
Definition wd_extra:N:=Eval vm_compute in match leaf_loop_fee (loop_guard wd_hashes) (loop_part wd_hashes) with Some n=>n|None=>0 end.
Definition wd_fee:N:=Eval vm_compute in statement_steps wd_hashes+wd_extra.


Print tx_fee. Print wd_fee.
End QdNc.

Module QdNd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qay QbW Qaf.
Import Qbc Q2a Qa5 QH7.
Import Parameters SourceSemantics.
Import Qav QcuE QcLS QaUo Qmo Qk2 Qis QpY QG.
Local Opaque guest_table evaluate function_body.
Import QcG Qfz QaN Qxa Qvr Qae.
Import panProps.
Import Qaa Qab Qgz QaYv Qa4Y Qa6t.
Open Scope N_scope.
 
Local Transparent function_body.
Definition tx_loop_body:=site tx_path payload.
Definition hash_mark (p:prog 64):bool:=match p with While _ (Seq (panLang.Call _ f _) _)=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition outside_hash f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit ["main";"htr_new_payload_request";"htr_payload"])).
Example tx_loop_body_marked:hash_mark tx_loop_body=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Example hash_exclusions:forallb(excluded_entry hash_mark outside_hash)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma request_lookup:FLOOKUP guest_table (strlit "htr_new_payload_request")=Some([(strlit "si",One);(strlit "out",One)],(function_body guestFn_htr_new_payload_request,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma payload_lookup:FLOOKUP guest_table (strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(function_body guestFn_htr_payload,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table tx_loop_body.
Definition hash_safe {F} (p:prog 64) (s:state 64 F):=forall u,reached p s tx_loop_body u ->guest_arenas u.
Definition hash_path {F} p:=forall s:state 64 F,mapped s ->guest_arenas s ->hash_safe p s.
Definition no_hash:=excludes_site hash_mark outside_hash.
Lemma no_hash_safe {F} p (s:state 64 F):code s=guest_table ->no_hash p=true ->hash_safe p s.
Proof.
intros C E u R;pose proof(excluded_reach _ _ hash_exclusions _ _ _ _ C E R) as Off;rewrite tx_loop_body_marked in Off;discriminate Off.
Qed.
Lemma hash_children {F} p (s:state 64 F):hash_mark p=false ->
(forall q u,child_run p s q u ->hash_safe q u) ->hash_safe p s.
Proof.
intros Off Step u R;destruct(reach_first _ _ _ _ R) as [(-> & ->)|(a & b & A & B)].
- rewrite tx_loop_body_marked in Off;discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma hash_path_skip {F} p:no_hash p=true ->@hash_path F p.
Proof. intros Q s M _;apply no_hash_safe;[exact(proj1 M)|exact Q]. Qed.
Lemma hash_path_decl {F} k sh e p:@hash_path F p ->@hash_path F (Dec k sh e p).
Proof.
intros Path s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma hash_path_seq {F} a b:@hash_path F a -> @hash_path F b ->
(forall s t:state 64 F,mapped s ->guest_arenas s ->evaluate(a,s)=(None,t) ->guest_arenas t) ->
@hash_path F (Seq a b).
Proof.
intros L R Keep s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply mapped_preserved;eassumption|eapply Keep;eassumption].
Qed.
Lemma hash_path_last {F} a b:@hash_path F a ->no_hash b=true ->@hash_path F (Seq a b).
Proof.
intros Left Right s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply no_hash_safe;[exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step))|exact Right].
Qed.
Lemma hash_path_bind {F} k sh f args p:hash_mark(DecCall k sh f args p)=false ->outside_hash f=true ->
@arena_call_effect F f -> @hash_path F p ->@hash_path F (DecCall k sh f args p).
Proof.
intros Mk Off Keep Path s M A;apply hash_children;[exact Mk|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>apply no_hash_safe;[exact(proj1 M)|exact(excluded_body _ _ hash_exclusions _ _ _ _ _ _ (proj1 M) E Off)] end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & Cl);rewrite(proj1 M) in L end.
apply Path.
+ match goal with E:evaluate(_,?entry)=_ |- _=>exact(mapped_preserved _ entry _ _ E M) end.
+ match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L (dec_clock s) z v M A E) end.
Qed.
Local Transparent tx_loop_body.
Lemma loop_open:exists g b,tx_loop_body=While g b /\no_hash b=true /\arena_check checkpoint_env b=true.
Proof. do 2 eexists;split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
 
Lemma hash_itself {F}:@hash_path F tx_loop_body.
Proof.
intros s M A u R;destruct loop_open as(g & b & Eq & Off & Chk);rewrite Eq in R.
assert(I:forall q v,reached (While g b) s q v ->(q=While g b /\guest_arenas v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> & Ax)|Ex];[|right;exact(exclusion_step _ _ hash_exclusions _ _ _ _ (proj1 Mx) Step Ex)].
inversion Step;subst;[right;exact Off|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_ |- _=>refine(arena_check_sound checkpoint_env checkpoint_env_sound _ Chk (dec_clock x) v r Mx Ax E _);destruct K as[->| ->];exact Logic.I end. }
destruct(I _ _ R)as[(_ & Q)|Q];[exact Q|].
exfalso;rewrite <-Eq in Q;revert Q;vm_compute;discriminate.
Qed.
Local Opaque tx_loop_body.
Lemma hash_route {F} f args ps body rt:FLOOKUP guest_table f=Some(ps,(body,rt)) ->@hash_path F body ->@hash_path F (panLang.Call (Some(None,None)) f args).
Proof.
intros Decl Body s M A;apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
Qed.
Lemma routine_effect {F} f ps body rt:FLOOKUP guest_table f=Some(ps,(body,rt)) ->arena_check checkpoint_env body=true ->@arena_call_effect F f.
Proof.
intros D C vs p ls sh L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
exact(arena_check_sound checkpoint_env checkpoint_env_sound _ C (set_locals ls s) t (Some(panSem.Return v)) M A E Logic.I).
Qed.
Lemma mark_lookup:FLOOKUP guest_table (strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Ltac route_step:=first [apply hash_path_decl
|eapply hash_path_bind;[reflexivity|vm_compute;reflexivity|first[apply alloc_arena_call|exact(routine_effect _ _ _ _ mark_lookup ltac:(vm_compute;reflexivity))]|]
|eapply hash_path_seq;[apply hash_path_skip;vm_compute;reflexivity| |intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]].
Lemma payload_path {F}:@hash_path F (function_body guestFn_htr_payload).
Proof.
unfold function_body;cbn [guestFn_htr_payload body];repeat route_step.
eapply hash_path_last;[exact(@hash_itself F)|vm_compute;reflexivity].
Qed.
Lemma request_path {F}:@hash_path F (function_body guestFn_htr_new_payload_request).
Proof.
unfold function_body at 1;cbn [guestFn_htr_new_payload_request body];do 2 route_step.
eapply hash_path_last;[eapply hash_route;[exact payload_lookup|exact(@payload_path F)]|vm_compute;reflexivity].
Qed.
Ltac main_step:=first [apply hash_path_decl
|eapply hash_path_last;[eapply hash_route;[exact request_lookup|exact(@request_path _)]|vm_compute;reflexivity]
|eapply hash_path_bind;[reflexivity|vm_compute;reflexivity|apply alloc_arena_call|]
|eapply hash_path_seq;[apply hash_path_skip;vm_compute;reflexivity| |first [apply decoded_arenas|intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Lemma main_hash_path {F}:@hash_path F after_mem_init.
Proof. unfold after_mem_init,main_body;cbn [guestFn_main body];repeat main_step. Qed.
Lemma main_hash_safe {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->hash_safe main_body s.
Proof.
intros M Base;change main_body with (Seq first_initializer after_mem_init);apply hash_children;[reflexivity|].
intros q u St;inversion St;subst.
- apply no_hash_safe;[exact(proj1 M)|vm_compute;reflexivity].
- apply main_hash_path;[eapply mapped_preserved;eassumption|eapply first_initializer_arenas;eassumption].
Qed.
Theorem tx_arenas {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s tx_loop_body u ->guest_arenas u.
Proof.
intros M Base;revert u;change(hash_safe QG.entry_call s);apply hash_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
exact(main_hash_safe (set_locals ls(dec_clock s)) M Base).
Qed.
Theorem tx_heap {F} (s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s tx_loop_body u ->has_heap u.
Proof.
intros M Base R;destruct(tx_arenas s u M Base R) as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]].
Qed.
End QdNd.

Module Qc8f.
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
Import Qje QU QdQ QT QN Qk2 Qa1 Qg3 QQ Qkv Qnj QaM Qgg Qau Qgz QaZ QaU Qaa QaW Qa3C Qsx QcM Qa4X QaYv QJ Qab QaL QaUu Qalv QaZU QsG Qa4Y Qa8S Qa6t.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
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
Import QG Qoc Qn5 Qly QLy Q8E.
Import QaN QaF QNB QN QT QQ QJ Qak Qg6 QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR.
Import QHJ Q6a Q8F Q8Y Qbf QxI QRB QFU Qwf QkZ QcG Q9P Qgw QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao Qo0 QAO QGN QrO Qay QHL.
Import Qx3 Qq6 Qrg Qvt QEz.
Import Qhv Qbch Qa7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.

Import QkZ Qagb.
Import QbaJ QrV.
Import Qbcm.
Import QbhR Q0T.
Import Qbmz QaMn.
Import QaeP Qbpa QrC.
Import QbrN.


Import Qfz QbA Qje QU QaN QgH QaF Qg3 QT QN QQ QcE.
Import Qkv QDN QtR QD9.
Import Qxz Qhv Qg6 Qa1 QKx Q0S Q0H Qji QacH QH7 Qain QasI Qaza QaM0.
Import Q71 QaIo IRBackCapDecoderItems Qa2s Qa7A.

Import QaM1 QJ Qaa Qay Qae QeU Qxa Qvr Qa4W QbKt Qdv Qcie Qb1p.
Import QdNc QdNd QbhS Qc8d QdNa Qvt Qav Qak.
 
Definition is_tx (b:prog 64):bool:=match b with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee (g:exp 64)(b:prog 64):option N:=if is_tx b then Some tx_fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee (normal_lookup fast_leaves) payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root (start:state 64 F):reached_env root start (normal_lookup fast_leaves).
Proof. intros f ps p sh n D Q;apply everywhere_reached;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Lemma tx_loop_reached:reached_budget QG.entry_call start tx_hashes tx_fee.
Proof. intros s r t k R M;exact(tx_hashes_priced F s M (tx_heap start s Ms Base R) r t k). Qed.
Lemma payload_reached:reached_budget QG.entry_call start payload thin_payload_fee.
Proof.
refine(reached_quote_with_loops _ start thin_loop_fee _ (leaves_reached _ start) _ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=tx_fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _ (tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply everywhere_reached;change(leaf_loop_fee (loop_guard wd_hashes) (loop_part wd_hashes)=Some price)in P.
exact(root_loop (loop_guard (site wd_path payload)) _ (loop_args (site wd_path payload)) _ price withdrawal_touch (proj2(proj2(proj2 payload_loops))) P).
Qed.
Definition thin_prices:=outer_prices total_requests |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:reached_env QG.entry_call start (normal_lookup thin_prices).
Proof.
intros f ps p sh n D Q;unfold normal_lookup,thin_prices,outer_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as <-;destruct payload_decl as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as <-;destruct requests_decl as(ps' & rt & D');rewrite D in D';injection D' as _ -> _;apply everywhere_reached,requests_work. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N3];[congruence|].
apply everywhere_reached;exact(leaf_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match normal_quote (normal_lookup thin_prices) (function_body guestFn_htr_new_payload_request) with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:phase_ok Merkle thin_merkle.
Proof.
intros input Gas out events E O ctxt s0 k res fin C D Run Outcome.
assert(Ms:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qav.declaration_base _ _ _ D)as B.
refine(reached_quote_sound _ _ (fun _ _=>None) _ (thin_env (set_clock k s0) Ms B) _ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.


Print thin_payload_fee. Print thin_merkle.
End Qc8f.

Module Qb8K.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaB Qat QaM QaG QaC QZ Qad Qqc Qaf QaP Qb9 QcF QcV.
Import QY Qdt QaD QfT QdA Qrf Qbx Qbw QaJ QFd QaA Qaj.
Import Qdn QiM Qpv Qb8 Qja QaS Qcv Qm8 Ql0 QnN.
Import Qan QbR Qjh Qjs Qax Qbc Qis Qkt QhN QcC Qe6 QgY.
Import Qcf Ql9 Qab QaI QgR QaY QeY QaM2 QaNh.
Import QfS QcE Qac QgQ QbJ Qhi Qag Qaa Qav QeP Qdg Qai QaO.
Import Qdx QBb QMc Qzv Qwr Qh8 QX5 QVE QZQ QOX.
Import QRY Q0I QXI QVO Q7Q Qadi Qabq.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qoc Qn5 Qly QLy Q8E QaN QaF QNB QN QT QQ QJ Qak Qg6.
Import QMP QE9 Qy3 QabY Q9B Q65 Qb3 QHE QuB Q3Q Q9C QQy.
Import QuI Qn7 Q66 QuP Q8f QBX QvT Qbs QbF QaR QHJ.
Import Q6a Q8F Q8Y Qbf QRB QFU Qwf QkZ QcG Q9P Qgw.
Import QUT QWj QaaK QeB QCk Q6M QbD QAb QrI Q7E Qao.
Import Qo0 QAO QrO QHL Qx3 Qq6 Qrg QEz QBM Qt4 QaFf Qacq.
Import Qxh QdD.
Import string.
Import QPO QYr Qg3 Q1s QbW QxI QJV QGN QZG Q0z Qy9 Q1q.
Import Q4E QbFL QbB4 QOY QD9 Qapa Qvt QaCO.

Import QH7 QlI QaU Qae Qdv Qay Qxa Qvr QaW5 QKe QaJN QKx Q71 Qa7C Qb7W.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbUN QbB9 Qbmo QauA.
 
Definition hashes_mark (p:prog 64):bool:=match p with Dec v _ _ (Dec t _ _ (Dec n _ _ (Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Theorem hashes_heap {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start versioned_program u ->has_heap u /\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:guest_arenas u).
{ refine(paired_source_arena hashes_mark start u versioned_program 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
split;[exists (w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h) in Low;change(w2n h<=2952790016) in High.
unfold Qxa.room,QeU.heap_credit;rewrite Ph;cbn [ValWord];change(w2n Qae.heap_limit) with 2952790016.
rewrite (proj2 (N.leb_le _ _) High). destruct (2952790016 <? 2952790016-w2n h) eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
Definition hashes_price:N:=Eval vm_compute in hashes_flat+hashes_rate*251658241.
Print hashes_price.
Theorem hashes_covered:covered_budget versioned_program hashes_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & Facts).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
intros u r z j At Mu E Nt W.
destruct(hashes_heap _ u M B U P At) as [Heap Cap].
pose proof(paid_budget _ _ _ _ _ (hashes_ok _ _) u r z j At Mu Heap E Nt W)as Le.
pose proof(N.mul_le_mono_l _ _ hashes_rate Cap);unfold hashes_price,hashes_flat,hashes_rate in *;lia.
Qed.
End Qb8K.

Module QbfY.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee (n:funname):nat:=
if bool_decide (n=strlit "bswap64") then 3%nat else
if bool_decide (n=strlit "st_le32") then 1%nat else
if bool_decide (n=strlit "st_be32") then 1%nat else
if bool_decide (n=strlit "u256_from_word") then 1%nat else
if bool_decide (n=strlit "u256_is_zero") then 3%nat else
if bool_decide (n=strlit "u256_bit") then 1%nat else
if bool_decide (n=strlit "u256_add_carry") then 2%nat else
if bool_decide (n=strlit "u256_add") then 3%nat else
if bool_decide (n=strlit "u256_sub") then 9%nat else
if bool_decide (n=strlit "mul64x64") then 5%nat else
if bool_decide (n=strlit "u256_mul") then 6%nat else
if bool_decide (n=strlit "u256_mul_full") then 20%nat else
if bool_decide (n=strlit "u256_divmod") then 1%nat else
if bool_decide (n=strlit "u256_div") then 1%nat else
if bool_decide (n=strlit "u256_to_be32") then 1%nat else
if bool_decide (n=strlit "sha256_block") then 326%nat else
if bool_decide (n=strlit "sha256_pair") then 535%nat else
if bool_decide (n=strlit "keccak_f1600") then 1100%nat else
if bool_decide (n=strlit "htab_item") then 3%nat else
if bool_decide (n=strlit "fp_mul") then 98%nat else
if bool_decide (n=strlit "fp_sqr") then 65%nat else
if bool_decide (n=strlit "mod_half") then 2%nat else
if bool_decide (n=strlit "fn_mul") then 2%nat else
if bool_decide (n=strlit "ec_double") then 4%nat else
if bool_decide (n=strlit "ec_add_affine") then 5%nat else
if bool_decide (n=strlit "lst_push") then 1%nat else
if bool_decide (n=strlit "stack_pop") then 1%nat else
if bool_decide (n=strlit "rmd_f") then 6%nat else
if bool_decide (n=strlit "blake2_g") then 5%nat else
if bool_decide (n=strlit "p256_fp_mul") then 95%nat else
if bool_decide (n=strlit "p256_fp_sqr") then 51%nat else
if bool_decide (n=strlit "p256_ec_double") then 4%nat else
if bool_decide (n=strlit "p256_ec_add_affine") then 5%nat else
if bool_decide (n=strlit "fq_mul") then 175%nat else
if bool_decide (n=strlit "bls_fp_add_raw") then 3%nat else
if bool_decide (n=strlit "bls_fp_sub_raw") then 4%nat else
if bool_decide (n=strlit "bls_fp_add") then 2%nat else
if bool_decide (n=strlit "bls_fp_sub") then 4%nat else
if bool_decide (n=strlit "bls_fp_mul") then 108%nat else
if bool_decide (n=strlit "bls_fp_shr1") then 2%nat else
if bool_decide (n=strlit "bls_fp_half_can") then 4%nat else
if bool_decide (n=strlit "bls_fp_from_be48") then 8%nat else
if bool_decide (n=strlit "fp2_set_one") then 5%nat else
if bool_decide (n=strlit "fp2_add") then 6%nat else
if bool_decide (n=strlit "fp2_mul") then 5%nat else
if bool_decide (n=strlit "fp2_mul_xi") then 3%nat else
if bool_decide (n=strlit "fp2_scale") then 5%nat else
if bool_decide (n=strlit "fp6_sub") then 1%nat else
if bool_decide (n=strlit "g1_add") then 3%nat else
if bool_decide (n=strlit "withdrawal_rlp_len") then 7%nat else
O.
Fixpoint cticks (k:nat)(p:crepLang.prog a) :=
match k with O=>p | Datatypes.S j=>crepLang.Seq crepLang.Tick (cticks j p) end.
Definition billed (m:fmap funname(list N*crepLang.prog a)):=
FMAP_MAP2 (fun '(name,(ns,p))=>(ns,cticks (entry_fee name) p)) m.
Definition charge (s:crepSem.state a F):=crepSem.set_code (billed (crepSem.code s)) s.
Definition code_rel ctxt m :=crep_to_loopProof.code_rel ctxt (billed m).
Definition rels (s:crepSem.state a F) (t:loopSem.state a F) ctxt l:=
state_rel s t /\ mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel (crepSem.globals s) (globals t) /\ code_rel ctxt (crepSem.code s) (code t) /\
locals_rel ctxt l (crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l :rels s t ctxt l -> crepSem.clock s=clock t.
Proof. intros (S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->
FLOOKUP (billed m) f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval (charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p : crepLang.prog a) (s : crepSem.state a F) budget :=
forall res s1 t ctxt l, crepSem.evaluate (p,s)=(res,s1) -> res<>Some crepSem.Error -> rels s t ctxt l ->
exists ck u, ck<=budget /\
evaluate (compile ctxt l p,set_clock (clock t+ck) t)=(nc_res res,u) /\
state_rel s1 u /\ mem_rel (crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\
globals_rel (crepSem.globals s1) (globals u) /\ code_rel ctxt (crepSem.code s1) (code u) /\
nc_post ctxt l res s1 u.


Definition atomic {a}(p:crepLang.prog a):Prop:=match p with
| crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False
| _=>True end.
Lemma atom_code {a F} p (s:crepSem.state a F) r u:atomic p ->
crepSem.evaluate(p,s)=(r,u) -> crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn [atomic];intros A E;try contradiction;
rewrite crepSem.evaluate_eqn in E|-*; cbn [crepSem.evaluate_body] in E|-*;
rewrite ?eval_charge;
try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;
cbn [charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];
repeat match type of E with context [match ?v with _=>_ end]=>destruct v eqn:? end;
try solve[injection E as <- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation (p:crepLang.prog a) b : crep_block_ticks p=Some b ->
atomic p -> forall s:crepSem.state a F, simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct (Qbco.source_block_simulation p b P (charge s) r (charge u) t ctx l
(atom_code _ _ _ _ A E) ok R) as (k&v&B&T&S&M&G&C&Post).
exists k,v;repeat (split;[assumption|]);destruct r as [[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval : forall (s:crepSem.state a F) (e : crepLang.exp a) v t ctxt tmp l p le ntmp nl,
crepSem.eval s e = SOME v /\
state_rel s t /\ mem_rel (crepSem.memory s) (memory t) (crepSem.memaddrs s) /\
globals_rel (crepSem.globals s) (globals t) /\
code_rel ctxt (crepSem.code s) (code t) /\
locals_rel ctxt l (crepSem.locals s) (locals t) /\
compile_exp ctxt tmp l e = (p, (le, (ntmp, nl))) /\
vmax ctxt < tmp ->
exists ck st, evaluate (nested_seq p, set_clock (clock t + ck) t) = (NONE, st) /\
eval st le = SOME (wlab_wloc v) /\
state_rel s st /\ mem_rel (crepSem.memory s) (memory st) (crepSem.memaddrs s) /\
globals_rel (crepSem.globals s) (globals st) /\
code_rel ctxt (crepSem.code s) (code st) /\
locals_rel ctxt nl (crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval (charge s) e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End QbfY.

Module Qbd2.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill (i:N) : nat :=
if i =? 84 then 3%nat else
if i =? 86 then 1%nat else
if i =? 88 then 1%nat else
if i =? 99 then 1%nat else
if i =? 102 then 3%nat else
if i =? 104 then 1%nat else
if i =? 115 then 2%nat else
if i =? 116 then 3%nat else
if i =? 117 then 9%nat else
if i =? 119 then 5%nat else
if i =? 120 then 6%nat else
if i =? 121 then 20%nat else
if i =? 129 then 1%nat else
if i =? 130 then 1%nat else
if i =? 147 then 1%nat else
if i =? 151 then 326%nat else
if i =? 154 then 535%nat else
if i =? 156 then 1100%nat else
if i =? 197 then 3%nat else
if i =? 206 then 98%nat else
if i =? 207 then 65%nat else
if i =? 211 then 2%nat else
if i =? 215 then 2%nat else
if i =? 223 then 4%nat else
if i =? 224 then 5%nat else
if i =? 437 then 1%nat else
if i =? 475 then 1%nat else
if i =? 627 then 6%nat else
if i =? 633 then 5%nat else
if i =? 645 then 95%nat else
if i =? 646 then 51%nat else
if i =? 650 then 4%nat else
if i =? 651 then 5%nat else
if i =? 661 then 175%nat else
if i =? 708 then 3%nat else
if i =? 709 then 4%nat else
if i =? 710 then 2%nat else
if i =? 711 then 4%nat else
if i =? 714 then 108%nat else
if i =? 718 then 2%nat else
if i =? 719 then 4%nat else
if i =? 725 then 8%nat else
if i =? 731 then 5%nat else
if i =? 734 then 6%nat else
if i =? 739 then 5%nat else
if i =? 741 then 3%nat else
if i =? 742 then 5%nat else
if i =? 750 then 1%nat else
if i =? 771 then 3%nat else
if i =? 844 then 7%nat else
O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p | S k=>Seq Tick (ticks k p) end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in (i,match p with Seq h b=>Seq h(ticks (bill i) b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted (p:list(N*prog 64)):=filter_skip (List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i (h p:prog 64) :
emitted [(i,Seq h (Seq Tick p))] = emitted [(i,Seq h p)].
Proof.
unfold emitted;cbn [List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct (flatten false h i _ [] []) as [x [b m]].
destruct (flatten false p i m [] []) as [y [d k]].
cbn [filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i (h p:prog 64) n :
emitted [(i,Seq h (ticks n p))] = emitted [(i,Seq h p)].
Proof. induction n;[reflexivity|cbn [ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list (ds:list (N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as [|[i p] ds IH];[reflexivity|].
assert(Head:emitted [meter(i,p)]=emitted [(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in *;cbn [List.map filter_skip] in *.
destruct (prog_to_section (meter (i,p))), (prog_to_section(i,p)).
cbn [filter_skip] in *. rewrite IH. now inversion Head.
Qed.
Lemma erased : emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End Qbd2.

Module QbKJ.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
 
Section Segments.
Context {a:N}.
 
 
Definition esc:N:=3.
Definition C:N:=10.
Variable extra:option N->N.
Fixpoint fee (p:wordLang.prog a)(post:N):N:=
match p with
| wordLang.Seq l r=>fee l (fee r post)
| wordLang.If _ _ _ l r=>N.max (fee l post)(fee r post)
| wordLang.Loop _ b _=>N.max C post+1
| wordLang.Call None d _ _=>C+extra d-1
| wordLang.Call (Some (_,(_, (q,_)))) d _ h=>extra d-1+N.max C (N.max (fee q post)(match h with None=>C|Some (_, (t,_))=>esc+fee t post end))
| wordLang.Tick=>post-1
| wordLang.Raise _ => C+1-esc
| wordLang.ShareInst _ _ _=>post+1
| wordLang.Break _|wordLang.Continue _|wordLang.Return _ _=>C
| _=>post end.
Fixpoint loops (p:wordLang.prog a):N:=
match p with
| wordLang.Seq l r|wordLang.If _ _ _ l r=>N.max(loops l)(loops r)
| wordLang.Loop _ b _=>N.max (fee b C) (loops b)
| wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>N.max (loops q)(match h with None=>0|Some (_, (t,_))=>loops t end)
| _=>0 end.
Fixpoint supported (p:wordLang.prog a) : bool :=
match p with
| wordLang.Seq l r|wordLang.If _ _ _ l r=>supported l && supported r
| wordLang.Loop _ b _=>supported b
| wordLang.Call (Some (_,(_, (q,_)))) _ _ h=>supported q && match h with None=>true|Some (_, (t,_))=>supported t end
| wordLang.Call None _ _ None=>true
| _=>match primitive_price p with Some _=>true|None=>false end end.
End Segments.
Definition premium (d:option N):N:=match d with
| None=>4 | Some i=>if i=?304 then 4 else if (i=?165)||(i=?319) then 2 else
if (i=?300)||(i=?301)||(i=?303)||(i=?333)||(i=?599) then 3 else 1 end.
Definition word_ok {a} (t:N*(N*wordLang.prog a)):bool:=
let p:=snd(snd t) in supported p && (fee premium p C <=? C+premium(Some(fst t))) && (loops premium p <=? C+1).

Lemma word_checked:List.forallb word_ok WordPipeline.optimized=true.
Proof. vm_compute;reflexivity. Qed.
End QbKJ.

Module Qb1q.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Definition due (post:N) (r:option(wordSem.result a)):=match r with
| None=>post | Some(wordSem.Exception _ _)=>7
| Some(wordSem.Result _ _)|Some(wordSem.Break _)|Some(wordSem.Continue _)=>10
| _=>0 end.
Definition paid ac p s post:Prop:=
exists k,bounded_goal k ac (p,s) /\
forall r u,wordSem.evaluate(p,s)=(r,u) ->
k+due post r+wordSem.clock u<=fee premium p post+wordSem.clock s.
Lemma seq_paid ac p q s post:
paid ac p s (fee premium q post) ->
(forall u,wordSem.evaluate(p,s)=(None,u) ->paid ac q u post) ->
paid ac (wordLang.Seq p q) s post.
Proof.
intros (k & B & L) H.
destruct(wordSem.evaluate(p,s))as[[z|] u]eqn:E.
- exists (sequence_grade p s k (fun _=>0));split.
+ apply sequence_simulation;[exact B|intros ? X;congruence].
+ specialize(L _ _ eq_refl);unfold sequence_grade;rewrite E;cbn [fst snd].
intros r t R;rewrite wev_seq,E in R;injection R as <- <-.
cbn [fee];destruct z;cbn [due]in *;lia.
- destruct(H _ eq_refl)as(j & D & J).
exists (sequence_grade p s k (fun _=>j));split.
+ apply sequence_simulation;[exact B|intros v X;rewrite E in X;injection X as <-;exact D].
+ specialize(L _ _ eq_refl);unfold sequence_grade;rewrite E;cbn [fst snd].
intros r t R;rewrite wev_seq,E in R;specialize(J _ _ R).
cbn [fee due] in *;lia.
Qed.
Lemma if_paid ac cmp reg ri p q s post:
paid ac p s post -> paid ac q s post -> paid ac (wordLang.If cmp reg ri p q) s post.
Proof.
intros (k & B & L)(j & D & J).
exists(branch_grade cmp reg ri s k j);split;[exact(branch_simulation _ _ _ _ _ _ _ _ _ B D)|].
intros r t R;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ R))as Mon.
unfold branch_grade;rewrite wordSem.evaluate_eqn in R;cbn [wordSem.evaluate_body]in R;cbn [fee].
destruct(wordSem.get_var reg s)as[x|];[destruct(wordSem.get_var_imm ri s)as[y|]|];
try destruct(wordSem.word_cmp cmp x y)as[[|]|];try solve[injection R as <- _;cbn[due];lia].
- specialize(L _ _ R);lia.
- specialize(J _ _ R);lia.
Qed.
End Credit.
End Qb1q.

Module QdNe.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Import Qb1q.
Import consts.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma call_path_credit post ret dest args h s p x r u z v :
call_child ret dest args h s=Some(p,x) -> wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) -> wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
z<>Some wordSem.Error ->
match call_follow ret h r u with
| None=>v=u /\ due post z<=due C r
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
destruct r as [[loc vals|loc val| | | | | |]|]; cbn [call_follow]; try (injection parent as <- <-; first [contradiction|split;reflexivity]).
+ destruct (_ || _)%bool; [injection parent as <- _; contradiction|].
destruct (wordSem.pop_env u) as [y|]; [|injection parent as <- _; contradiction].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
+ destruct h as [[hv [handler [lab1 lab2]]]|]; [|injection parent as <- <-; split;reflexivity].
destruct (negb _); [injection parent as <- _; contradiction|].
destruct (bool_decide _); [exact parent|injection parent as <- _; contradiction].
- injection C0 as <- <-. destruct (bool_decide _); [|injection parent as <- _; contradiction].
rewrite (proj2 (N.eqb_neq _ _) nz),body in parent.
destruct r as [[| | | | | | |]|];injection parent as <- <-;try contradiction;split;reflexivity.
Qed.

Lemma miss ret dest args h s z v post:
wordSem.evaluate(wordLang.Call ret dest args h,s)=(z,v) ->
(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->due post z=0.
Proof.
intros R A;unfold call_child in A;wev R.
destruct (wordSem.get_vars args s);[|injection R as <- _;reflexivity].
destruct (wordSem.bad_dest_args dest args);[injection R as <- _;reflexivity|].
destruct (wordSem.find_code _ _ _)as[[ys [q ss]]|];[|injection R as <- _;reflexivity].
destruct ret as [[vs [live [ret [l1 l2]]]]|].
- destruct (_ || _)%bool;[injection R as <- _;reflexivity|].
destruct(wordSem.cut_envs live (wordSem.locals s));[|injection R as <- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;reflexivity|discriminate].
- destruct(bool_decide _);[|injection R as <- _;reflexivity].
destruct A as[Z|Z];[rewrite Z in R;injection R as <- _;reflexivity|discriminate].
Qed.
End Credit.
End QdNe.

Module Qc8g.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Import Qb1q.
Import QdNe.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma cont_fee post ret dest args h r u q y :
call_follow ret h r u=Some(q,y) ->
premium dest+fee premium q post+C<=fee premium(wordLang.Call ret dest args h) post+1+due C r.
Proof.
unfold call_follow. destruct ret as [[vs [live [k labels]]]|],r as [[| | | | | | |]|];try discriminate.
- destruct(wordSem.pop_env u);[|discriminate];intros [= <- _];cbn[fee due];unfold C;lia.
- destruct h as[[v [p lab]]|];[|discriminate];intros [= <- _];cbn[fee due];unfold C,esc;lia.
Qed.
Lemma paid_call ac ret dest args h s post:
(forall p x,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
paid ac p x C /\ fee premium p C<=C+premium dest) ->
(forall p x r u q y,call_child ret dest args h s=Some(p,x) ->wordSem.clock s<>0 ->
wordSem.evaluate(p,x)=(r,u) ->call_follow ret h r u=Some(q,y) ->paid ac q y post) ->
paid ac (wordLang.Call ret dest args h) s post.
Proof.
intros Body Next.
assert(Off:(wordSem.clock s=0 \/ call_child ret dest args h s=None) ->
paid ac (wordLang.Call ret dest args h) s post).
{ intro A;exists (0+0);split.
- apply call_components;destruct A;intros;congruence.
- intros z v D;rewrite(miss _ _ _ _ _ _ _ _ D A);pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));lia. }
destruct(N.eq_dec(wordSem.clock s)0)as[Z|NZ];[apply Off;auto|].
destruct(call_child ret dest args h s)as[[p x]|]eqn:X;[|apply Off;auto].
destruct(Body _ _ eq_refl NZ)as((k & K & L) & Fee).
pose proof(proj1(proj2(child_fields _ _ _ _ _ _ _ X)))as T.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U; specialize(L _ _ eq_refl).
destruct(wordSem.evaluate(wordLang.Call ret dest args h,s))as[z v]eqn:D.
destruct(decide(z=Some wordSem.Error))as[Bad|Ok].
{ exists 0;split.
- intros ? ? ? ? ? ? ? ? ? ? ? ? [run [good _]];congruence.
- intros ? ? E;rewrite D in E;injection E as <- <-;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ D));subst z;cbn[due];lia. }
pose proof(call_path_credit post _ _ _ _ _ _ _ _ _ _ _ X NZ U D Ok)as Path.
destruct(call_follow ret h r u)as[[q y]|]eqn:Y.
- destruct(Next _ _ _ _ _ _ eq_refl NZ U Y)as(j & J & B).
exists(k+j);split.
+ apply call_components.
* intros a1 a2 A _;rewrite X in A;injection A as <- <-;exact K.
* intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as <- <-;rewrite U in E;injection E as <- <-;rewrite Y in F0;injection F0 as <- <-;exact J.
+ intros ? ? E;rewrite D in E;injection E as <- <-.
specialize(B _ _ Path);pose proof(proj2(follow_fields _ _ _ _ _ _ Y)).
pose proof(cont_fee post ret dest args h r u q y Y);lia.
- exists(k+0);split.
+ apply call_components.
* intros a1 a2 A _;rewrite X in A;injection A as <- <-;exact K.
* intros a1 a2 a3 a4 a5 a6 A _ E F0;rewrite X in A;injection A as <- <-;rewrite U in E;injection E as <- <-;congruence.
+ intros ? ? E;rewrite D in E;injection E as <- <-;destruct Path as[-> Le].
destruct ret as[[vs [live [pr labels]]]|];cbn[fee];lia.
Qed.
End Credit.
End Qc8g.

Module Qc8h.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Import Qb1q.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma basic_paid ac p b s post:primitive_price p=Some b ->paid ac p s post.
Proof.
intros P;destruct p;try discriminate P;
first [exists 0;split;[apply tick_free|]
|exists b;split;[apply primitive_simulation;exact P|]];
intros r t E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E))as Mon;
injection P as <-;cbn [fee];unfold C,esc;wev E.
all: repeat match type of E with
| context [if ?d then _ else _]=>destruct d eqn:?
| context [match ?v with _=>_ end]=>destruct v eqn:?
end;try solve[injection E as <- _;cbn[due];lia].
all:try solve[injection E as <- <-;cbn[due];unfold wordSem.dec_clock;ws_fields;lia].
- apply N.eqb_neq in Heqb;injection E as <- <-;cbn[due];change(wordSem.clock(wordSem.dec_clock s))with(wordSem.clock s-1);lia.
- destruct m;cbn[wordSem.share_inst wordSem.sh_mem_store wordSem.sh_mem_store_byte wordSem.sh_mem_store16 wordSem.sh_mem_store32 wordSem.sh_mem_set_var]in E;
repeat match type of E with
| context [if ?d then _ else _]=>destruct d eqn:?
| context [match ?v with _=>_ end]=>destruct v eqn:?
| context [wordSem.sh_mem_store ?a ?b ?s]=>unfold wordSem.sh_mem_store in E
| context [wordSem.sh_mem_store_byte ?a ?b ?s]=>unfold wordSem.sh_mem_store_byte in E
| context [wordSem.sh_mem_store16 ?a ?b ?s]=>unfold wordSem.sh_mem_store16 in E
| context [wordSem.sh_mem_store32 ?a ?b ?s]=>unfold wordSem.sh_mem_store32 in E
end;try solve[injection E as <- _;cbn[due];lia].
all:unfold wordSem.sh_mem_set_var in E;repeat match type of E with context [match ?v with _=>_ end]=>destruct v end;injection E as <- _;cbn[due];lia.
Qed.
End Credit.
End Qc8h.

Module Qc8i.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Import Qb1q.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Lemma loop_paid ac names p en s post:
fee premium p C<=11 ->
(forall x,wordSem.cut_state (names,LN) s=Some x ->paid ac p x C) ->
(forall x r u,wordSem.cut_state (names,LN) s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
paid ac (wordLang.Loop names p en) (wordSem.dec_clock u) post) ->
paid ac (wordLang.Loop names p en) s post.
Proof.
intros P B H.
destruct(wordSem.cut_state (names,LN) s)as[x|]eqn:X.
2:{ exists(loop_step_grade names p s (fun _=>0)(fun _=>0));split.
- apply loop_step;intros;congruence.
- unfold loop_step_grade;rewrite X;intros r t R;rewrite wev_loop,X in R;injection R as <- <-;cbn[due fee];ws_fields;lia. }
destruct(B x eq_refl)as(k & K & L).
pose proof(proj1(wcut_state_fields _ _ _ X))as Clock.
destruct(wordSem.evaluate(p,x))as[r u]eqn:U.
specialize(L _ _ eq_refl).
assert(A:exists j,(wordSem.cont_loop r=true ->wordSem.clock u<>0 ->
bounded_goal j ac (wordLang.Loop names p en,wordSem.dec_clock u) /\
forall z v,wordSem.evaluate(wordLang.Loop names p en,wordSem.dec_clock u)=(z,v) ->
j+due post z+wordSem.clock v<=fee premium(wordLang.Loop names p en) post+wordSem.clock(wordSem.dec_clock u))).
{ destruct(wordSem.cont_loop r)eqn:R;[|exists 0;congruence].
destruct(N.eq_dec (wordSem.clock u)0)as[Z|NZ];[exists 0;intros;contradiction|].
destruct(H x r u eq_refl U R NZ)as(j & J);exists j;intros;exact J. }
destruct A as(j & J).
exists(loop_step_grade names p s (fun _=>k)(fun _=>j));split.
- apply loop_step.
+ intros y Y;rewrite X in Y;injection Y as <-;exact K.
+ intros y q v Y V R Z;rewrite X in Y;injection Y as <-;rewrite U in V;injection V as <- <-;exact(proj1(J R Z)).
- unfold loop_step_grade;rewrite X,U;intros z v V;rewrite wev_loop,X,U in V.
cbn[fee];unfold C in *.
destruct(wordSem.cont_loop r)eqn:R.
+ assert(Q:due 10 r=10)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
destruct(wordSem.clock u=?0)eqn:Z.
* injection V as <- <-;cbn[due];unfold wordSem.flush_state;ws_fields;lia.
* apply N.eqb_neq in Z;pose proof(proj2(J eq_refl Z) _ _ V)as M;cbn[fee]in M;unfold C,wordSem.dec_clock in M;ws_fields;lia.
+ destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
* apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W.
-- pose proof(proj1(wcut_state_fields _ _ _ W));injection V as <- <-;cbn[due]in *;lia.
-- injection V as <- <-;cbn[due]in *;ws_fields;lia.
* destruct r as[[| | | | | | |]|];try discriminate;injection V as <- <-;cbn[due]in *;lia.
Qed.
End Credit.
End Qc8i.

Module QctT.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Import Qb1q.
Import Qc8g Qc8h Qc8i.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Definition valid (code:num_map(N*wordLang.prog a)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true /\ fee premium q C<=C+premium(Some i) /\ loops premium q<=11.
Lemma support_no_install p:supported p=true ->wordConvs.no_install p.
Proof.
revert p;fix IH 1;intros p B;destruct p;cbn[supported primitive_price]in B;
unfold wordConvs.no_install;cbn[wordConvs.not_created_subprogs];try discriminate;try exact Logic.I.
- destruct o as [[vs [live [ret labels]]]|],o1 as [[v [handler [l1 l2]]]|];try discriminate.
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
Lemma child_credit ret dest args h s p x :
call_child ret dest args h s=Some(p,x) ->
exists idx n, lookup idx (wordSem.code s)=Some(n,p) /\ premium (Some idx)<=premium dest.
Proof.
intros C. destruct (child_fields _ _ _ _ _ _ _ C) as (_ & _ & i & n & L).
destruct dest as [d|].
- unfold call_child in C. destruct (wordSem.get_vars args s); [|discriminate].
unfold wordSem.find_code in C. destruct (lookup d (wordSem.code s)) as [[m q]|] eqn:E; [|discriminate].
destruct (LENGTH _ =? m); [|discriminate].
destruct ret as [[vs [live rest]]|]; cbn in C.
+ destruct (wordSem.cut_envs _ _); [|discriminate]. injection C as <- _. exists d,m; split; [exact E|lia].
+ injection C as <- _. exists d,m; split; [exact E|lia].
- exists i,n. split; [exact L|]. unfold premium. repeat match goal with |-context[if ?test then _ else _]=>destruct test end;lia.
Qed.


Lemma continuation ret dest args h r u q y:
supported(wordLang.Call ret dest args h)=true ->loops premium(wordLang.Call ret dest args h)<=11 ->
call_follow ret h r u=Some(q,y) ->supported q=true /\ loops premium q<=11.
Proof.
destruct ret as [[vs [live [p labels]]]|],h as[[v [handler lab]]|],r as[[| | | | | | |]|];
cbn[call_follow supported loops];try solve[intros;discriminate].
all:repeat match goal with |-context[match wordSem.pop_env ?u with _=>_ end]=>destruct(wordSem.pop_env u) end;
intros A L E;try discriminate;apply Bool.andb_true_iff in A as[B D];injection E as <- _;split;first[assumption|lia].
Qed.
End Credit.
End QctT.

Module Qb8L.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import QbKJ.
Import Qb1q.
Import Qc8g Qc8h Qc8i.
Import QctT.
Section Credit.
Context {a:N} {c F:Type}.
Implicit Types (s x u y:wordSem.state a (N*c) F) (p q:wordLang.prog a).
Theorem word_credit ac cap:forall p s post,
wordSem.clock s<=cap -> valid(wordSem.code s) ->supported p=true ->loops premium p<=11 ->paid ac p s post.
Proof.
induction cap as [cap lower] using (well_founded_induction N.lt_wf_0).
induction p using wordConvs.prog_nested_ind;intros st post Lim Tab Supp Loop;
try solve[eapply basic_paid;reflexivity|discriminate Supp].
- apply paid_call.
+ intros q x Call NZ;destruct(child_fields _ _ _ _ _ _ _ Call)as(E & T & _).
destruct(child_credit _ _ _ _ _ _ _ Call)as(i & n & Look & Le).
destruct(Tab _ _ _ Look)as(Q & Price & Cy).
split;[apply(lower (wordSem.clock x));try lia;try assumption;now rewrite E|lia].
+ intros b x r u q y Call NZ Run Follow.
destruct(child_fields _ _ _ _ _ _ _ Call)as(E & T & i & n & Look).
destruct(continuation _ _ _ _ _ _ _ _ Supp Loop Follow)as[Q Cy].
destruct(follow_fields _ _ _ _ _ _ Follow)as[Ey Ty].
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ Run)).
assert(U:valid(wordSem.code x))by now rewrite E.
apply(lower (wordSem.clock y));try lia;try assumption.
now rewrite Ey,(stable _ _ _ _ U (proj1(Tab _ _ _ Look)) Run).
- cbn[supported loops]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B].
apply seq_paid;[apply IHp1;try assumption;lia|].
intros u E;pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
apply IHp2;try assumption;try lia;now rewrite(stable _ _ _ _ Tab A E).
- cbn[supported loops]in Supp,Loop;apply Bool.andb_true_iff in Supp as[A B].
apply if_paid;[apply IHp1|apply IHp2];try assumption;lia.
- cbn[supported loops]in Supp,Loop;apply loop_paid;[lia| |].
+ intros x X;apply IHp;try assumption;try lia;[rewrite(proj1(wcut_state_fields _ _ _ X));lia|now rewrite(cut_code _ _ _ X)].
+ intros x r u X E R NZ.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
pose proof(proj1(wcut_state_fields _ _ _ X)).
assert(T:valid(wordSem.code x))by now rewrite(cut_code _ _ _ X).
apply(lower (wordSem.clock(wordSem.dec_clock u)));[unfold wordSem.dec_clock;ws_fields;lia|lia| |exact Supp|exact Loop].
change(valid(wordSem.code u));now rewrite(stable _ _ _ _ T Supp E).
Qed.
End Credit.

Theorem optimized_valid:valid(fromAList WordPipeline.optimized).
Proof.
intros i n q L;rewrite lookup_fromAList in L;apply ALOOKUP_In in L.
pose proof word_checked as H;rewrite List.forallb_forall in H;specialize(H _ L).
unfold word_ok in H;cbn[fst snd]in H;rewrite !Bool.andb_true_iff,!N.leb_le in H;unfold C in *;change (10+1) with 11 in H;tauto.
Qed.
End Qb8L.

Module Qb8M.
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
Import Qb8L QctT QbKJ Qb1q.
Section Run.
Context {a:N} {c ffi_t:Type}.
Theorem priced_entry : forall ac start (s : wordSem.state a (N * c) ffi_t) k res s1 (t : stackSem.state a c ffi_t) lens,
valid(wordSem.code s) -> premium (Some start)=1 ->
wordSem.evaluate (wordLang.Call NONE (SOME start) [0] NONE, s) = (res, s1) /\
res <> SOME wordSem.Error /\ state_rel ac k 0 0 s t lens 0 ->
exists ck (t1 : stackSem.state a c ffi_t) res1,
ck<=wordSem.clock s+10 /\
evaluate (Call NONE (inl start) NONE, set_clock (clock t + ck) t) = (res1, t1) /\
(n2w 1 : word a) <> n2w 0 /\ (n2w 2 : word a) <> n2w 0 /\
if ⌜OPTION_MAP compile_result res = res1⌝ then
wordSem.ffi s1 = ffi t1 /\ wordSem.clock s1 = clock t1
else
res1 = SOME (Halt (Word (n2w 2))) /\
isPREFIX (io_events (ffi t1)) (io_events (wordSem.ffi s1)) /\
the (wordSem.stack_limit s1 + 1) (wordSem.stack_max s1) > wordSem.stack_limit s1.
Proof.
intros ac start s k res s1 t lens price zero (Hev & Hres & H).
pose proof H as HS. sr_destr HS.
destruct (word_credit ac (wordSem.clock s) (wordLang.Call None (Some start) [0] None) s 10 (N.le_refl _) price eq_refl (N.le_0_l _)) as (b & B & L).
specialize (L _ _ Hev). cbn [fee] in L. rewrite zero in L. unfold C in L.
assert (Bound:b<=wordSem.clock s+10) by lia.
destruct (B k 0 0 res s1 t Nil (LENGTH (bitmaps t)) Nil
(LENGTH (bitmaps t)) (Seq Skip (Call NONE (inl start) NONE)) lens) as (ck & t1 & res1 & bound & Ev & HR).
{ split; [exact Hev|]. split; [exact Hres|]. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|].
split; [cbn; reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; reflexivity|].
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
exists ck, t1, res1. split; [lia|]. rewrite evaluate_Seq_Skip in Ev. split; [exact Ev|].
split; [apply n2w_neq0; [exact Hgd|lia|lia]|]. split; [apply n2w_neq0; [exact Hgd|lia|lia]|].
destruct (decide (OPTION_MAP compile_result res = res1)) as [E|E].
- rewrite bd_true' by exact E. rewrite bd_false' in HR by (intros C; exact (C E)).
destruct res as [[x ys|x y|bn|cn| | |fe|]|];
first [ exact HR
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR)
| exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ (proj1 HR))
| destruct HR as (l0 & l & HR0 & _); exact (state_rel_ffi_clock _ _ _ _ _ _ _ _ HR0) ].
- rewrite bd_false' by exact E. rewrite bd_true' in HR by exact E. exact HR.
Qed.

End Run.
End Qb8M.

Module QcKl.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import Qbd2.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped (x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb (bill (fst x)) O end.
Lemma map_meter (f:N*prog a -> N*prog a) ds:
(forall x,shaped x=true -> meter(f x)=f(meter x)) ->
forallb shaped ds=true -> map meter (map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as [|x ds IH];[reflexivity|].
cbn [map forallb];rewrite Bool.andb_true_iff;intros (X & Y);now rewrite C,IH.
Qed.
Lemma on_body (f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks (bill i)p))) ->
forall x,shaped x=true -> meter(f x)=f(meter x).
Proof.
intros I C [i p] H.
destruct (bill i) eqn:B.
- pose proof (I i p) as E. destruct (f (i,p)) as [j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f (p:prog a) n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter (stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter (stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k (p:prog a) n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter (map(stack_remove.prog_comp j off k) ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next (p:prog a) n k:stack_alloc.next_lab(ticks n p) k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k (p:prog a) n:
stack_alloc.comp i k (ticks n p)=let '(q,l):=stack_alloc.comp i k p in (ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter (map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End QcKl.

Module Qb1r.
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

Definition receives (d:N):bool:=List.existsb (N.eqb d) [128;256;306;308;146;661;714;786].
Section Growth.
Context {a:N} (sizes:spt N).
Definition edge_ok (bonus:bool) (x y:prog a):bool:=
match dest_case x y with
|None=>true
|Some(k,d)=>match lookup d sizes with
|None=>false
|Some l=>(l<=?k)||(bonus && receives d)
end end.
Fixpoint legal (bonus:bool) (p:prog a):bool:=
match p with
|Seq x y=>edge_ok bonus x y && (legal bonus x && legal bonus y)
|If _ _ _ l r=>legal bonus l && legal bonus r
|Loop b=>legal bonus b
|Call (Some(q,_)) _ h=>legal bonus q && match h with Some(t,_)=>legal bonus t|None=>true end
|Install _ _ _ _ _=>false
| _=>true end.
Definition checked_func (d:N)(p:prog a):bool:=
(match p with Seq(StackAlloc n) _=>match lookup d sizes with Some k=>n=?k|None=>false end|_=>true end)
&& legal true p && (if receives d then legal false p else true).
Context {c F:Type}.
Definition valid (s:state a c F):Prop:=
(forall d p,lookup d (code s)=Some p ->checked_func d p=true) /\
(forall i,fst(snd(compile_oracle s i))=[]).
Lemma valid_run p (s:state a c F) r t:evaluate(p,s)=(r,t) -> valid s ->valid t.
Proof.
intros E (V & O);destruct(evaluate_code_bitmaps p s r t E)as(k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (V n q L)|].
apply in_map_iff in M as(x & <- & Hx);apply In_GENLIST_iff in Hx as(i & Hi & ->).
rewrite sptree.lookup_fromAList in L;apply ALOOKUP_In in L.
change (List.In (n,q) (fst(snd(compile_oracle s i)))) in L;rewrite O in L;contradiction.
- intros i;rewrite Eo;apply O.
Qed.
Lemma known_func (s:state a c F) d p:valid s -> lookup d (code s)=Some p ->legal true p=true.
Proof. intros(V & _) E;specialize(V _ _ E);unfold checked_func in V;rewrite !Bool.andb_true_iff in V;tauto. Qed.
Lemma known_call (s:state a c F) d p:valid s -> find_code d (regs s)(code s)=Some p ->legal true p=true.
Proof.
intros V;destruct d;cbn[find_code];[apply(known_func s _ _ V)|].
destruct(FLOOKUP _ _)as[[|l tag]|];try discriminate;destruct(tag=?0);[apply(known_func s _ _ V)|discriminate].
Qed.
End Growth.
End Qb1r.

Module QbyA.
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

Import Qbd2 QcKl Qb1r.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb (fun t=>checked_func idx (fst t) (snd t)) ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a)) t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t (p:prog a)n:comp t (ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter (stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body (fun '(n,b)=>(n,comp_top (collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite <-RawCalls.rawCalls_eq; symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End QbyA.

Module QbKK.
Import Base.
Import alist sptree.
Import stackLang stack_to_lab lab_filter.

Import List.
Import ListNotations.
Open Scope N_scope.

 
Definition bill (i:N) : nat :=
if i =? 151 then 25%nat else if i =? 154 then 43%nat else if i =? 661 then 8%nat else O.
Fixpoint ticks {a} (n:nat) (p:prog a) :=
match n with O=>p | S k=>Seq Tick (ticks k p) end.
Definition meter {a} (x:N*prog a) :=
let '(i,p):=x in (i,match p with Seq h b=>Seq h(ticks (bill i) b)|_=>p end).
Definition metered:=List.map meter StackNames.renamed.
Definition emitted (p:list(N*prog 64)):=filter_skip (List.map prog_to_section p).

Import misc.

Import stack_to_labProof.
Lemma tick_erases i (h p:prog 64) :
emitted [(i,Seq h (Seq Tick p))] = emitted [(i,Seq h p)].
Proof.
unfold emitted;cbn [List.map prog_to_section stack_alloc.next_lab flatten is_Seq].
destruct (flatten false h i _ [] []) as [x [b m]].
destruct (flatten false p i m [] []) as [y [d k]].
cbn [filter_skip]. rewrite !append_Append,!append_List.
rewrite !List.filter_app. reflexivity.
Qed.
Lemma many_erased i (h p:prog 64) n :
emitted [(i,Seq h (ticks n p))] = emitted [(i,Seq h p)].
Proof. induction n;[reflexivity|cbn [ticks];rewrite tick_erases;assumption]. Qed.
Lemma erased_list (ds:list (N*prog 64)):emitted(List.map meter ds)=emitted ds.
Proof.
induction ds as [|[i p] ds IH];[reflexivity|].
assert(Head:emitted [meter(i,p)]=emitted [(i,p)])by(destruct p;try reflexivity;apply many_erased).
unfold emitted in *;cbn [List.map filter_skip] in *.
destruct (prog_to_section (meter (i,p))), (prog_to_section(i,p)).
cbn [filter_skip] in *. rewrite IH. now inversion Head.
Qed.
Lemma erased : emitted metered=emitted StackNames.renamed.
Proof. apply erased_list. Qed.
End QbKK.

Module Qc8j.
Import Base.
Import words.
Import sptree.
Import stackLang.

Import QbKK.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Meter.
Context {a:N}.
Definition shaped (x:N*prog a) :=
match snd x with Seq _ _=>true|_=>Nat.eqb (bill (fst x)) O end.
Lemma map_meter (f:N*prog a -> N*prog a) ds:
(forall x,shaped x=true -> meter(f x)=f(meter x)) ->
forallb shaped ds=true -> map meter (map f ds)=map f(map meter ds).
Proof.
intros C;induction ds as [|x ds IH];[reflexivity|].
cbn [map forallb];rewrite Bool.andb_true_iff;intros (X & Y);now rewrite C,IH.
Qed.
Lemma on_body (f:N*prog a ->N*prog a) :
(forall i p,fst(f(i,p))=i) ->
(forall i h p,meter(f(i,Seq h p))=f(i,Seq h(ticks (bill i)p))) ->
forall x,shaped x=true -> meter(f x)=f(meter x).
Proof.
intros I C [i p] H.
destruct (bill i) eqn:B.
- pose proof (I i p) as E. destruct (f (i,p)) as [j q]eqn:A;cbn in E;subst j.
assert(F:forall r:prog a,meter(i,r)=(i,r))by(intro r;destruct r;cbn[meter];try rewrite B;reflexivity).
rewrite !F,A;reflexivity.
- destruct p;try solve[cbn[shaped fst snd]in H;rewrite B in H;discriminate];apply C.
Qed.
Lemma rename_ticks f (p:prog a) n:stack_names.comp f(ticks n p)=ticks n(stack_names.comp f p).
Proof. induction n;[reflexivity|cbn[ticks stack_names.comp];now rewrite IHn]. Qed.
Lemma rename_meter f ds:forallb shaped ds=true ->
map meter (stack_names.compile f ds)=stack_names.compile f(map meter ds).
Proof.
apply(map_meter (stack_names.prog_comp f)),on_body;[reflexivity|].
intros i h p;cbn[stack_names.prog_comp stack_names.comp meter];now rewrite rename_ticks.
Qed.
Lemma remove_ticks j off k (p:prog a) n:stack_remove.comp j off k(ticks n p)=ticks n(stack_remove.comp j off k p).
Proof. induction n;[reflexivity|cbn[ticks stack_remove.comp];now rewrite IHn]. Qed.
Lemma remove_meter j off k ds:forallb shaped ds=true ->
map meter (map(stack_remove.prog_comp j off k) ds)=map(stack_remove.prog_comp j off k)(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_remove.prog_comp stack_remove.comp meter];now rewrite remove_ticks.
Qed.
Lemma alloc_next (p:prog a) n k:stack_alloc.next_lab(ticks n p) k=stack_alloc.next_lab p k.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma alloc_ticks i k (p:prog a) n:
stack_alloc.comp i k (ticks n p)=let '(q,l):=stack_alloc.comp i k p in (ticks n q,l).
Proof.
induction n;cbn[ticks stack_alloc.comp];[now destruct(stack_alloc.comp i k p)|].
rewrite IHn;now destruct(stack_alloc.comp i k p).
Qed.
Lemma alloc_meter ds:forallb shaped ds=true ->
map meter (map stack_alloc.prog_comp ds)=map stack_alloc.prog_comp(map meter ds).
Proof.
apply map_meter,on_body;[reflexivity|].
intros i h p;cbn[stack_alloc.prog_comp stack_alloc.next_lab stack_alloc.comp meter].
rewrite alloc_next. destruct(stack_alloc.comp i _ h)as[h' k];rewrite alloc_ticks.
now destruct(stack_alloc.comp i k p).
Qed.
End Meter.
End Qc8j.

Module QbrO.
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

Import QbKK Qc8j Qb1r.

Definition ds:=List.map meter(snd(snd(snd Stack.stackResult))).
Definition idx:=collect_info ds LN.
Definition approved:=List.forallb (fun t=>checked_func idx (fst t) (snd t)) ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma info_meter {a} (l:list(N*prog a)) t:collect_info(List.map meter l)t=collect_info l t.
Proof.
revert t;induction l as[|[i p]l IH];intro t;[reflexivity|].
destruct p;cbn[List.map collect_info meter seq_stack_alloc];apply IH.
Qed.
Lemma comp_ticks {a} t (p:prog a)n:comp t (ticks n p)=ticks n(comp t p).
Proof. induction n;[reflexivity|cbn[ticks comp comp_seq dest_case];now rewrite IHn]. Qed.
Lemma compile_meter {a} (l:list(N*prog a)):List.forallb shaped l=true ->
List.map meter (stack_rawcall.compile l)=stack_rawcall.compile(List.map meter l).
Proof.
unfold stack_rawcall.compile. rewrite info_meter.
apply map_meter;apply(on_body (fun '(n,b)=>(n,comp_top (collect_info l LN)b)));[reflexivity|]. intros i h p;cbn[meter comp_top];now rewrite comp_ticks.
Qed.
Definition raw:=List.map meter RawCalls.rawCalls.
Lemma raw_eq:stack_rawcall.compile ds=raw.
Proof. unfold ds,raw;rewrite <-RawCalls.rawCalls_eq; symmetry;apply compile_meter;vm_compute;reflexivity. Qed.
End QbrO.

Module QbrP.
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
Import Qcix Qciy Qciz.


Import QaHj QbKK Qc8j QbrO QbVj.

Definition allocated:=List.map meter StackAllocation.allocated.
Definition measured_removed:=List.map meter StackRemoval.removed.
Lemma approved_raw : List.forallb shaped RawCalls.rawCalls=true.
Proof. vm_compute;reflexivity. Qed.
Lemma approved_alloc : List.forallb shaped StackAllocation.allocated=true.
Proof. vm_compute;reflexivity. Qed.
Lemma approved_removed : List.forallb shaped StackRemoval.removed=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile (backend.data_conf baselineBackendConfig) raw=allocated.
Proof.
unfold raw,allocated;rewrite <-StackAllocation.allocated_eq.
unfold stack_alloc.compile;rewrite List.map_app,alloc_meter by exact approved_raw;reflexivity.
Qed.
Lemma removed_eq:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof.
unfold allocated,measured_removed;rewrite <-StackRemoval.removed_eq.
unfold stack_remove.compile;rewrite List.map_app,remove_meter by exact approved_alloc;reflexivity.
Qed.
Lemma renamed_eq:stack_names.compile guest_names measured_removed=metered.
Proof.
unfold measured_removed,metered;rewrite <-StackNames.renamed_eq,rename_meter by exact approved_removed;reflexivity.
Qed.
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
End QbrP.

Module QaV2.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.
 
Import QbmB Qb8L Qb8M.

Import QbKK QbrO QbrP QbKJ QctT.
Import sptree.
Fixpoint wticks (n:nat)(p:wordLang.prog 64) :=
match n with Datatypes.O=>p|Datatypes.S m=>wordLang.Seq wordLang.Tick (wticks m p)end.
Definition wmeter (x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in (i,(k,wticks (bill i) p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.


Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f)) QbrO.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList QbrO.raw ->
(forall i, fst (snd (stackSem.compile_oracle s i))=[]) -> fixed_table s.
Proof.
intros code oracle. split.
- intros idx p L. rewrite code,lookup_fromAList in L; apply ALOOKUP_In in L.
pose proof no_alloc as approved. apply List.forallb_forall with (x:=(idx,p)) in approved; [exact approved|exact L].
- intros i k p H; rewrite oracle in H; discriminate.
Qed.

Definition guest_raw_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList ds) co s.
End QaV2.

Module QaTg.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.
 
Import QbmB Qb8L Qb8M.

Import Qbd2 QbyA QbKJ QctT.
Import sptree.

Definition wticks:=QaV2.wticks.
Definition wmeter (x:N*(N*wordLang.prog 64)) :=
let '(i,(k,p)):=x in (i,(k,wticks (bill i) p)).
Definition measured_words:=List.map wmeter WordPipeline.optimized.
End QaTg.

Module Qcif.
Import Base.
Import list.

Import Qbd2 QaTg.

Open Scope N_scope.
Fixpoint lticks (k:nat)(p:loopLang.prog 64):=match k with
| O=>p | S j=>loopLang.Seq loopLang.Tick (lticks j p) end.
Definition lmeter (x:N*(list N*loopLang.prog 64)) :=
let '(i,(k,p)):=x in (i,(k,lticks (bill i) p)).
Definition measured_loops:=List.map lmeter FrontendLoops.loops.
Definition front_words:=List.map wmeter FrontendWords.words.
Lemma vars k p l:loopLang.acc_vars(lticks k p)l=loopLang.acc_vars p l.
Proof. induction k;auto. Qed.
Lemma comp_ticks k i args p:loop_to_word.comp_func i args(lticks k p)=
QaV2.wticks k(loop_to_word.comp_func i args p).
Proof.
unfold loop_to_word.comp_func;rewrite vars.
induction k;[reflexivity|].
cbn [lticks QaV2.wticks loop_to_word.comp]. rewrite <-IHk.
destruct(loop_to_word.comp _ _ _);reflexivity.
Qed.
Lemma front_eq:loop_to_word.compile measured_loops=front_words.
Proof.
unfold measured_loops,front_words;rewrite <-FrontendWords.words_eq.
generalize FrontendLoops.loops. induction l as [|[i [args p]] l IH];[reflexivity|].
unfold loop_to_word.compile,loop_to_word.compile_prog in *.
cbn [List.map lmeter wmeter MAP];rewrite comp_ticks,IH;reflexivity.
Qed.
End Qcif.

Module QctU.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY.
Import Qcif.


Definition charged_guest:=List.map (fun '(f,(ns,p))=>(f,(ns,cticks (entry_fee f)p))) FrontendCrep.crep.
Definition charged_loops:=crep_to_loop.compile_prog (ISA riscv_config) charged_guest.
Lemma charged_front:loop_to_word.compile charged_loops=front_words.
Proof. vm_compute;reflexivity. Qed.
End QctU.

Module Qc8k.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QaIr QbfY.
Import Qcif.


Import QctU.
Lemma charged_code:code_rel2 guest_loop_context (alist_to_fmap charged_guest) (fromAList charged_loops).
Proof.
assert(F:make_funcs FrontendCrep.crep=make_funcs charged_guest).
{ unfold make_funcs,charged_guest;generalize FrontendCrep.crep;intro l.
rewrite !LENGTH_length,length_map.
set(ch:=fun x:funname*(list N*crepLang.prog 64)=>let '(f,(ns,p)):=x in (f,(ns,cticks (entry_fee f)p))).
assert (N:MAP FST (List.map ch l)=MAP FST l)by(subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn [MAP List.map FST];f_equal;assumption]).
assert (L:MAP (fun x=>LENGTH(FST(SND x))) (List.map ch l)=MAP (fun x=>LENGTH(FST(SND x))) l)by(clear N;subst ch;induction l as[|[f[ns p]]l IH];[reflexivity|cbn [MAP List.map FST SND];f_equal;assumption]).
rewrite N,L;reflexivity. }
unfold guest_loop_context;rewrite F.
apply (mk_ctxt_code_imp_code_rel2 _ _ (strlit "main") (match ALOOKUP charged_guest (strlit "main") with Some (_,p)=>p|_=>crepLang.Skip end)).
split; vm_compute; reflexivity.
Qed.
End Qc8k.

Module Qc8l.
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

 
Import QbKW QbKX Qa98 QcY8.
Section Entry.
Context {a : N} {B C Ffi : Type}.
Theorem weighted_aligned_entry (cost:work a->N) : forall (mc_conf : machine_config a B C) (code : list (sec a))
(coracle : N -> config * list (sec a)) (c c' : config) (asm_conf : asm_config a) bytes (ms : B)
cbspace (t : asm_state a) m dm sdm i (ffi : ffi_state Ffi),
mc_conf_ok mc_conf /\
(no_share_mem_inst code ->
compiler_oracle_ok coracle c'.(labels) (LENGTH bytes) asm_conf mc_conf.(ffi_names)) /\
good_code (asmProps.config mc_conf.(target)) (@LN (spt N)) code /\
asm_conf = asmProps.config mc_conf.(target) /\
c.(labels) = LN /\ c.(pos) = 0 /\
lab_to_target.compile asm_conf c code = SOME (bytes, c') /\
c'.(lab_to_target.ffi_names) = SOME mc_conf.(ffi_names) /\
good_init_state mc_conf ms bytes cbspace t m dm sdm /\
MAP (fun rec => w2n (get_pc mc_conf.(target) ms) + entry_pc rec) c'.(shmem_extra) =
DROP i (MAP w2n mc_conf.(ffi_entry_pcs)) /\
mc_conf.(mmio_info) =
ZIP (GENLIST (fun index => index + i) (LENGTH c'.(shmem_extra)),
MAP (fun rec => (nbytes rec, (Addr (addr_reg rec) (n2w (addr_off rec)),
(reg rec, (n2w (exit_pc rec) + get_pc mc_conf.(target) ms)%w)))) c'.(shmem_extra)) /\
no_install_or_no_share_mem code mc_conf.(ffi_names) /\
mmio_pcs_min_index mc_conf.(ffi_names) = SOME i /\
cbspace + LENGTH bytes + ffi_offset * (i + 3) < dimword a /\
(forall ffis, c.(lab_to_target.ffi_names) = SOME ffis ->
EVERY (fun x => ⌜exists s, x = ExtCall s⌝) ffis) ->
forall extra,filter_skip extra=filter_skip code -> forall ticks out u,
let original := make_init mc_conf ffi t m dm sdm ms extra (lab_to_target.compile asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace coracle in
labSem.evaluate (labSem.set_clock ticks (align_dm (align_sdm original)))=(Halt out,u) ->
exists layout labs,
remove_labels (init_clock c) asm_conf 0 LN (TAKE i mc_conf.(ffi_names)) (filter_skip code)=Some(layout,labs) /\
let filtered := make_init mc_conf ffi t m dm sdm ms (filter_skip code) (compile_lab asm_conf)
(get_pc mc_conf.(target) ms+n2w (LENGTH bytes))%w cbspace ((fun '(c0,cs)=>(c0,filter_skip cs)) ∘ coracle) in
state_rel (mc_conf,(layout,(labs,get_pc mc_conf.(target) ms))) filtered t ms /\ oracle_tie mc_conf ms filtered /\
exists v,labSem.evaluate (labSem.set_clock ticks filtered)=(Halt out,v) /\ labSem.ffi v=labSem.ffi u /\
lab_weight cost (labSem.set_clock ticks filtered)<=lab_weight cost (labSem.set_clock ticks (align_dm (align_sdm original))).
Proof.
intros mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre extra Erased ticks out u orig run.
destruct (priced_lab_entry mc prog orac c c' ac bytes ms space t m dm sdm i ffi pre)
as (layout & labs & check & machine & tie).
exists layout,labs. split;[exact check|]. split;[exact machine|]. split;[exact tie|].
pose proof (proj1 (proj1 pre)) as dim. pose proof run as whole.
change (labSem.evaluate(align_dm(align_sdm(labSem.set_clock ticks orig)))=(Halt out,u)) in run.
rewrite evaluate_align_dm,evaluate_align_sdm in run by exact dim.
destruct (labSem.evaluate (labSem.set_clock ticks orig)) as [r v] eqn:E.
injection run as -> <-.
change (labSem.ffi (align_dm (align_sdm v))) with (labSem.ffi v).
match goal with |- exists w,labSem.evaluate (labSem.set_clock ticks ?f)=_ /\ _ =>
assert (Rel:lab_filterProof.state_rel f orig) end.
{ split;[exists (compile_lab ac);split;[|reflexivity]|discriminate].
apply state_eq_intro; try reflexivity. all: cbn [orig make_init labSem.pc];rewrite ?lab_filterProof.adjust_pc_0, ?Erased; try reflexivity;rewrite <-Erased;reflexivity. }
destruct (filtered_halt_within _ _ _ _ _ Rel E) as (w & halt & trace). exists w. split;[exact halt|]. split;[exact trace|].
change (labSem.set_clock ticks (align_dm (align_sdm orig))) with (align_dm (align_sdm (labSem.set_clock ticks orig))).
rewrite (lab_weight_align cost (labSem.set_clock ticks orig) dim).
exact (filtered_weight cost _ _ ticks _ _ Rel E ltac:(discriminate)).
Qed.

End Entry.
End Qc8l.

Module QcKm.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QbKK.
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
End QcKm.

Module QbU9.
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

 
Import QbKW QbKX.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbKV.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaJS QaOL Qbf2 Qb88 Qpc.
Import LabPrice QbrU QbGa Qb87 QbKU QaPC.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import Qbw9 Qa98 QbYz QcD4 Qc8l QcKm QbKK.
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
End QbU9.

Module QctV.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QbKK QcKm QbU9.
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
End QctV.

Module Qc8m.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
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
Import QaXc QbU9.
Theorem guest_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.memory_assumption guest_names bitmaps 0 (guest_lab_start input ms).
Proof.
intros R. destruct bootstrap_endpoint_heap_registers as (_ & H11 & H12 & H13).
destruct R as (_ & Hpc & _). rewrite bootstrap_endpoint_pc in Hpc.
exists (n2w sourceBase),(n2w stackStart),(n2w ramEnd),(n2w (initDataRam+24)).
split;[change (Word (asmSem.regs bootstrapEndpoint 11)=Word(n2w sourceBase));rewrite H11;reflexivity|].
split;[change (Word (asmSem.regs bootstrapEndpoint 12)=Word(n2w stackStart));rewrite H12;reflexivity|].
split;[change (Word (asmSem.regs bootstrapEndpoint 13)=Word(n2w ramEnd));rewrite H13;reflexivity|].
change (labSem.mem (guest_lab_start input ms)) with (packedWordMemory installedMemory).
split;[exact (installed_source_header_word 0 ltac:(lia))|].
split;[rewrite baseline_bitmap_end_address;exact (installed_source_header_word 1 ltac:(lia))|].
split;[rewrite (proj1 (proj2 original_literal_sizes));exact (installed_source_header_word 2 ltac:(lia))|].
change (wordSem.position (labSem.code_buffer (guest_lab_start input ms))) with (get_pc riscvTarget ms+n2w(LENGTH nativeCode))%w.
change (wordSem.space_left (labSem.code_buffer (guest_lab_start input ms))) with 3788.
rewrite Hpc,(proj1 original_literal_sizes).
split;[exact (installed_source_header_word 3 ltac:(lia))|].
split;[exact (installed_source_header_word 4 ltac:(lia))|].
split;[reflexivity|]. do 5 (split;[vm_compute;reflexivity|]).
change (labSem.mem_domain (guest_lab_start input ms)) with (baselineDataDomain INTER (fun w=>byte_aligned w)).
replace (baselineDataDomain INTER (fun w=>byte_aligned w)) with
(((fun w:word 64=>byte_aligned w) INTER baselineBitmapByteDomain) UNION (baselineHeapStackDomain INTER (fun w=>byte_aligned w))).
2: { exact (rearrange baselineHeapStackDomain baselineBitmapByteDomain byte_aligned). }
apply pan_to_targetProof.STAR_same_memory;[apply baseline_bitmap_installed_separation|exact guest_heap_part|].
apply rearrange_disjoint,baseline_bitmap_heap_stack_disjoint.
Qed.
End Qc8m.

Module QbhT.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import QbKK QbU9 QctV QbrO QaV2 QbrP.
Local Opaque metered ds measured_removed allocated.
Lemma checked_guest_stack : stack_to_labProof.good_code guest_frame_reg ds.
Proof. unfold stack_to_labProof.good_code;repeat split;vm_compute;reflexivity. Qed.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList measured_removed) stack_oracle (named_start input ms).
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle allocated (removed_start input ms).
Proof.
pose proof (stack_to_labProof.initialization_discharge guest_names (backend.data_conf baselineBackendConfig) false (asm.addr_offset ac)
guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location ds stack_oracle
(fromAList metered) stack_oracle guest_saved (guest_lab_start input ms) checked_guest_stack) as D.
assert (saved : EVERY (fun r=>@bool_decide (stack_names.find_name guest_names (r+guest_frame_reg-2) IN guest_saved) (classical_decision _)) [2;3;4]).
{ apply EVERY_Forall;rewrite Forall_forall;intros r H;apply bool_decide_spec;apply MEM_set.
cbn in H;destruct H as [<-|[<-|[<-|H]]];try contradiction;vm_compute;reflexivity. }
specialize (D ltac:(intros;repeat split;reflexivity) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) riscv_names_bijective saved).
rewrite QbrO.raw_eq,QbrP.allocated_eq in D.
unfold removed_start,named_start. rewrite <-QbrP.removed_eq. exact D.
Qed.

Import Qc8m.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. apply stack_to_labProof.memory_assumption_propagates;
[exact riscv_names_bijective|right;reflexivity|exact (guest_memory_setup input ms R)].
Qed.

Definition allocated_start input ms :=
stack_removeProof.make_init_any guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms := guest_raw_input stack_oracle (allocated_start input ms).
Definition word_oracle (_:N) : (N*lab_to_target.config)*list(N*(N*wordLang.prog 64)) :=
((LENGTH bitmaps,guest_target_config),[]).
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Lemma concrete_full_init input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_to_labProof.full_make_init (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit
guest_frame_reg (asm.addr_offset ac) bitmaps ds (guest_lab_start input ms) guest_saved 0 stack_oracle=
(compiled_stack_start input ms,Some(allocated_start input ms)).
Proof.
intros R. destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
unfold stack_to_labProof.full_make_init. cbv zeta.
unfold guest_data_conf. rewrite QbrO.raw_eq,QbrP.allocated_eq.
change (stack_to_lab.jump (backend.stack_conf baselineBackendConfig)) with false.
fold guest_gen.
fold guest_heap_limit guest_frame_reg.

assert (cd:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated=measured_removed) by exact QbrP.removed_eq.
rewrite cd.
fold guest_names. rewrite QbrP.renamed_eq.

change (stack_removeProof.make_init_opt guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList allocated) (removed_start input ms)=Some v) in opt.
match goal with |- (stack_allocProof.make_init _ _ _ (stack_removeProof.make_init_any _ _ _ _ ?o1 _ _ _ _ (stack_namesProof.make_init _ _ ?o2 (stack_to_labProof.make_init _ ?o3 ?rs _ _))),_) = _ =>
change o1 with stack_oracle; change o2 with stack_oracle; change o3 with stack_oracle;
assert (E:rs=MAP (stack_names.find_name guest_names) [2;3;4]) by (vm_compute;reflexivity); try rewrite E
end.
fold (named_start input ms). fold (removed_start input ms).

refine (f_equal (fun x => (compiled_stack_start input ms,x)) _). change (stack_removeProof.make_init_opt guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac) guest_frame_reg (fromAList allocated) (removed_start input ms)=Some (allocated_start input ms)). unfold allocated_start. Local Transparent stack_removeProof.make_init_any. unfold stack_removeProof.make_init_any;rewrite opt;reflexivity.
Qed.
Lemma initial_word_invariant input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
comp_semantics.init_state_ok ac CompilerConfig.regs (compiled_stack_start input ms) word_oracle.
Proof.
intro R. eapply (stack_to_labProof.IMP_init_state_ok ac CompilerConfig.regs bitmaps (List.tl bitmaps) word_oracle stack_oracle).
split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|]. split;[right;reflexivity|].
split;[intro;repeat split;reflexivity|]. split;[reflexivity|exact (concrete_full_init input ms R)].
Qed.
End QbhT.

Module QctW.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbU9 QctV QbhT.
Lemma installed_read_pointers input ms :
stack_removeProof.read_pointers (removed_start input ms) = (n2w sourceBase,(n2w stackStart,n2w ramEnd)).
Proof.
assert (reg: forall r,In r [2;3;4] -> FLOOKUP (stackSem.regs (removed_start input ms)) r =
Some (labSem.read_reg (stack_names.find_name guest_names r) (guest_lab_start input ms))).
{ intros r H. apply stack_to_labProof.initial_renamed_regs; [apply riscv_names_bijective|exact H]. }
unfold stack_removeProof.read_pointers; rewrite (reg 2),(reg 3),(reg 4) by (simpl;auto).
destruct bootstrap_endpoint_heap_registers as (_ & A & B & C).
change ((asmSem.regs bootstrapEndpoint 11,(asmSem.regs bootstrapEndpoint 12,asmSem.regs bootstrapEndpoint 13)) = (n2w sourceBase,(n2w stackStart,n2w ramEnd))).
rewrite A,B,C;reflexivity.
Qed.
Lemma opt_init_limits {a c F} gen mh bm dsp co jump off k cd (s t:stackSem.state a c F) :
stack_removeProof.make_init_opt gen mh bm dsp co jump off k cd s=Some t ->
stack_removeProof.stack_heap_limit_ok t (stack_removeProof.get_stack_heap_limit mh (stack_removeProof.read_pointers s)).
Proof.
unfold stack_removeProof.make_init_opt.
destruct (evaluate _) as [[r|] u];[discriminate|].
destruct (classical_dec _) as [H|H];[|discriminate].
intro E;injection E as <-.
destruct H as (curr & other & bp & len & H).
do 17 destruct H as [_ H];exact (proj1 H).
Qed.
Lemma installed_limits input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stack_removeProof.stack_heap_limit_ok (allocated_start input ms) (2097104,1944059904).
Proof.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
pose proof (opt_init_limits _ _ _ _ _ _ _ _ _ _ _ opt) as H.
rewrite installed_read_pointers in H.
assert (E:stack_removeProof.get_stack_heap_limit guest_heap_limit ((n2w sourceBase:word 64),(n2w stackStart,n2w ramEnd))=(2097104,1944059904)) by (vm_compute;reflexivity).
rewrite E in H.
unfold allocated_start,stack_removeProof.make_init_any;rewrite opt;exact H.
Qed.
End QctW.

Module QdNf.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.



Import QbKK QaV2 QbrO.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY (fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions (reg_count ac-(5+LENGTH (avoid_regs ac))) prg) measured_words.
Proof. vm_compute;reflexivity. Qed.
End QdNf.

Module Qc8n.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import QbrO QaV2 QbhT QdNf.
Definition compiled_word_start input ms :=
comp_semantics.make_init ac CompilerConfig.regs (compiled_stack_start input ms) (fromAList measured_words) word_oracle.
Local Opaque allocated_start stack_removeProof.make_init_any.
Lemma raw_input_bitmaps {c F} co (s:stackSem.state 64 c F) :
stackSem.bitmaps (guest_raw_input co s)=stackSem.bitmaps s.
Proof. reflexivity. Qed.
Lemma installed_stack_bitmaps input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
stackSem.bitmaps (compiled_stack_start input ms)=Artifacts.bitmaps.
Proof.
unfold compiled_stack_start;rewrite raw_input_bitmaps.
Local Transparent allocated_start. unfold allocated_start;rewrite stack_removeProof.make_init_any_bitmaps.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
rewrite opt;reflexivity.
Qed.
Local Opaque allocated_start.
Lemma raw_input_code {c F} co (s:stackSem.state 64 c F) :
stackSem.code (guest_raw_input co s)=fromAList ds.
Proof. reflexivity. Qed.
Lemma installed_word_stack_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
state_rel.state_rel ac CompilerConfig.regs 0 0 (compiled_word_start input ms) (compiled_stack_start input ms) [] 0.
Proof.
unfold compiled_word_start. apply compiled_initial_relation.
rewrite stack_result_eq. split;[apply raw_input_code|]. split;[reflexivity|].
split;[exact (initial_word_invariant input ms R)|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[apply ALOOKUP_NONE;vm_compute;discriminate|].
split;[rewrite (installed_stack_bitmaps input ms R)|exact optimized_conventions].
assert (E:fst Stack.stackResult=Artifacts.bitmaps) by (vm_compute;reflexivity).
change (isPREFIX (fst Stack.stackResult) Artifacts.bitmaps);rewrite E;apply isPREFIX_REFL.
Qed.
End Qc8n.

Module Qcig.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import QbyA QaTg QbhT Qc8n.
Definition compiled_word_start input ms :=
comp_semantics.make_init ac CompilerConfig.regs (compiled_stack_start input ms) (fromAList measured_words) word_oracle.
End Qcig.

Module Qc8o.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ QbU9 QctV QbhT QctW.
Lemma installed_heap input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let s:=allocated_start input ms in
FLOOKUP (stackSem.store s) stackLang.CurrHeap=Some (Word (n2w sourceBase)) /\
stackSem.mdomain s=allocated_domain /\
stackSem.sh_mdomain s=stackSem.sh_mdomain (removed_start input ms) /\
(forall a, a IN allocated_domain -> stackSem.memory s a=stackSem.memory (removed_start input ms) a).
Proof.
intros s. set (s2:=removed_start input ms).
pose proof (named_discharge input ms) as HD.
pose proof (removed_memory_setup input ms R) as HP.
pose proof (pan_to_targetProof.init_code_pre_from_initialization _ _ _ _ _ _ _ _ _ _ _ HD HP) as Pre.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _ (conj HD HP)) as (v & opt & _).
destruct HD as (HEv & HOrc & HCo & HCd & Hsp8 & HOne & HSaved & HNoStack & HNoStore & HNoAlloc & HMaxHeap).
assert (CR:stack_removeProof.code_rel false (addr_offset ac) guest_frame_reg (fromAList QbrP.allocated) (stackSem.code s2)).
{ eapply stack_removeProof.IMP_code_rel;split;eassumption. }
assert (Err:lookup stack_remove.stack_err_lab (stackSem.code s2)=Some (stack_remove.halt_inst (n2w 2))).
{ unfold s2;rewrite HCd,lookup_fromAList;reflexivity. }
pose proof (stack_removeProof.init_code_thm guest_gen guest_heap_limit guest_frame_reg bitmaps 0 s2 false (addr_offset ac) (fromAList QbrP.allocated) stack_oracle (conj Pre (conj CR (conj HCo (conj HOrc (conj Err HMaxHeap)))))) as Facts.
fold s2 in Facts,opt.
destruct (stackSem.evaluate (stack_remove.init_code guest_gen guest_heap_limit guest_frame_reg,s2)) as [[res|] t] eqn:E;[contradiction|].
destruct Facts as ((w2 & w3 & w4 & R2 & A2 & O2 & R4 & A4 & L24 & O4 & O3 & R3) & Rel & F & Init & Md & Sh & Mem).
assert (ptr:=installed_read_pointers input ms);fold s2 in ptr.
unfold stack_removeProof.read_pointers in ptr;rewrite R2,R3,R4 in ptr;cbn [THE wordSem.theWord] in ptr.
injection ptr as E2 E3 E4;subst w2 w3 w4.
assert (bound:=O3 ltac:(repeat split;vm_compute;reflexivity || discriminate)).
set (red:=stack_removeProof.init_reduce guest_gen false (addr_offset ac) guest_frame_reg (fromAList QbrP.allocated) bitmaps 0 stack_oracle t).
assert (eqs:s=red).
{ unfold s,allocated_start,stack_removeProof.make_init_any. fold s2. rewrite opt.
exact (reduced_when_initialized _ _ _ _ _ _ _ _ _ _ _ _ E opt). }
fold red in Rel,Mem. rewrite eqs.
assert (dom:stackSem.mdomain red=allocated_domain).
{ unfold red,stack_removeProof.init_reduce; cbv zeta;cbn [stackSem.mdomain].
rewrite (stack_removeProof.FAPPLY_SOME _ _ _ O2),(stack_removeProof.FAPPLY_SOME _ _ _ bound).
cbn [wordSem.theWord]. unfold allocated_domain;f_equal;vm_compute;reflexivity. }
split.
- unfold stack_removeProof.state_rel in Rel. destruct Rel as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Curr & _).
rewrite <-Curr;exact O2.
- split;[exact dom|]. split;[symmetry;exact Sh|].
intros a H. symmetry;apply (proj1 (fun2set_eq _ _ _) Mem);rewrite dom;exact H.
Qed.
End Qc8o.

Module QdNg.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qcif QbrO QaTg QbU9 QbhT QctW Qcig Qc8o.
Definition metered_initial input mem k target_mem :=
let s:=guest_loop_initial input mem k target_mem in
@loopSem.mk_state 64 HostMemory (loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s) k (fromAList measured_loops)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList measured_loops)(fromAList front_words).
Proof.
intros i args p L;split.
- rewrite <-front_eq;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY (fun f => ALL_DISTINCT (fst (snd f))) measured_loops) by (vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem (w : wordSem.state 64 c HostMemory) len :
let s:=metered_initial input mem (wordSem.clock w) (wordSem.memory w) in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP (wordSem.store w) stackLang.CurrHeap=Some (Word (loopSem.base_addr s)) ->
FLOOKUP (wordSem.store w) stackLang.HeapLength=Some (Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList front_words -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad; discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code (fromAList front_words) (compiled_word_start input ms).
Lemma initial_fields {c F} co (s:stackSem.state 64 c F) :
let t:=QaV2.guest_raw_input co s in
stackSem.mdomain t=stackSem.mdomain s /\ stackSem.sh_mdomain t=stackSem.sh_mdomain s /\
stackSem.memory t=stackSem.memory s /\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
crep_to_loopProof.mem_rel installed_pan_memory (wordSem.memory (unoptimized_word_start input ms))
(crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
Proof.
destruct (installed_heap input ms R) as (_ & _ & _ & M).
intros a H;rewrite <- installed_crep_domain in H.
change (packedWordMemory installedMemory a=stackSem.memory (QaV2.guest_raw_input stack_oracle (allocated_start input ms)) a).
rewrite (proj1 (proj2 (proj2 (initial_fields stack_oracle (allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel
(metered_initial input installed_pan_memory (wordSem.clock w) (wordSem.memory w)) w.
Proof.
intros w;apply (guest_word_state_rel _ _ _ (n2w 1944059904*bytes_in_word)%w).
all: pose proof (initial_fields stack_oracle (allocated_start input ms)) as (Md & Sd & Sm & St).
- change (stackSem.mdomain (QaV2.guest_raw_input stack_oracle (allocated_start input ms))=crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
rewrite Md,(proj1 (proj2 (installed_heap input ms R)));apply installed_crep_domain.
- change (stackSem.sh_mdomain (QaV2.guest_raw_input stack_oracle (allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1 (proj2 (proj2 (installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change (stackSem.be (compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps QbrO.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps QbrO.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (QaV2.guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (QaV2.guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
End QdNg.

Module QcKn.
Import Base.
Import sptree alist.
Import list.
Import wordLang word_depth.

Import Qbd2 QaTg.

Open Scope N_scope.
Definition table:=spt(N*prog 64).
Definition charges (u v:table):Prop:=forall i,
lookup i v=option_map (fun '(n,p)=>(n,wticks (bill i)p)) (lookup i u).
Lemma loaded:charges(fromAList WordPipeline.optimized)(fromAList measured_words).
Proof.
unfold charges,measured_words;intro i;rewrite !lookup_fromAList.
generalize WordPipeline.optimized. induction l as [|[j [n p]] l IH];[reflexivity|].
cbn [List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma deleted u v d:charges u v -> charges(delete d u)(delete d v).
Proof. intros H i;rewrite !lookup_delete,H;destruct(decide _);reflexivity. Qed.
Lemma tick_graph u i ns m k p:call_graph u i ns m(wticks k p)=call_graph u i ns m p.
Proof.
destruct (@call_graph_eqns 64)as(A & _ & _ & _ & _ & _ & _ & L).
induction k;[reflexivity|].
cbn [wticks QaV2.wticks];rewrite A,IHk. specialize(L u i ns m Tick);cbn beta iota in L;rewrite L.
unfold mk_Branch;repeat destruct(decide _);congruence.
Qed.
Lemma charge_graph m (u v:table) i ns p:charges u v ->
call_graph v i ns m p=call_graph u i ns m p.
Proof.
destruct (@call_graph_eqns 64)as(A & B & C & D & E & F & G & L).
remember(size u)as x;revert u v i ns p Heqx.
induction x as[x IH]using(well_founded_induction N.lt_wf_0).
intros u v i ns p X H;remember(m-LENGTH ns)as y;revert ns i p Heqy.
induction y as[y J]using(well_founded_induction N.lt_wf_0).
intros ns i p Y.
induction p using wordConvs.prog_nested_ind;
try solve[rewrite !A || rewrite !B || rewrite !D || rewrite !E || rewrite !F || rewrite !G;congruence];
try solve[match goal with |- call_graph _ _ _ _ ?t=_=>exact(eq_trans(L v i ns m t)(eq_sym(L u i ns m t)))end].
rewrite !C. destruct dest as[d|];[|reflexivity].
rewrite H. destruct(lookup d u)as[[w b]|]eqn:U;[|reflexivity]. cbn[option_map].
destruct ret as[[z [z1 [cont [j k]]]]|].
- assert(S:call_graph (delete d v)d[d]m b=call_graph (delete d u)d[d]m b).
{ refine(IH(size(delete d u)) _ _ _ _ _ _ eq_refl (deleted _ _ d H)).
rewrite X,size_delete;destruct(decide(lookup d u=None));[congruence|].
pose proof(lookup_size _ _ _ U);lia. }
destruct h as[[z2 [eh [j2 k2]]]|];cbn beta iota zeta in *;rewrite ?Bool.andb_false_r,tick_graph,S;repeat match goal with Eq:call_graph v _ _ _ _ = _ |- _ => rewrite Eq end;reflexivity.
- destruct(LENGTH ns <? m)eqn:K;[|reflexivity].
apply N.ltb_lt in K. assert(Lt:m-LENGTH(d::ns)<y). 2:{ rewrite tick_graph,(J _ Lt _ d b eq_refl);reflexivity. }
unfold LENGTH in *;cbn [length];lia.
Qed.

Lemma full_graph i: full_call_graph i (fromAList measured_words)=full_call_graph i(fromAList WordPipeline.optimized).
Proof.
assert(Q:size(fromAList measured_words)=size(fromAList WordPipeline.optimized))by(vm_compute;reflexivity).
unfold full_call_graph;rewrite Q,(loaded i).
destruct(lookup i(fromAList WordPipeline.optimized))as[[k p]|];[|reflexivity].
cbn [option_map];rewrite tick_graph, (charge_graph _ _ _ _ _ _ loaded);reflexivity.
Qed.
End QcKn.

Module Qb8N.
 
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
Context {a : N} {c ffi_t : Type}.
Local Abbreviation state := (state a c ffi_t).
Local Abbreviation compile_fun :=
(c -> list (N * (N * prog a)) -> option (list word8 * (list (word a) * c))).
Definition local_sim (len:N)(prog prog':wordLang.prog a) := forall st:state,
domain (locals st) = set (even_list len) -> gc_fun_const_ok (gc_fun st) ->
exists perm',
let '(res, rst) := evaluate (prog, set_permute perm' st) in
if bool_decide (res = SOME Error) then True else
let '(res', rcst) := evaluate (prog', st) in
res = res' /\ word_state_eq_rel rst rcst /\
match res with
| NONE => True
| SOME (Break _) => True
| SOME (Continue _) => True
| SOME _ => locals rst = locals rcst
end.

Definition code_rel (src dst:num_map(N*prog a)) :=
forall i n p,lookup i src=Some(n,p) ->
exists q,lookup i dst=Some(n,q) /\ local_sim n p q /\ no_install q /\ no_alloc q.
Lemma call_match (st : state) l o1 o' x args prog locsize :
code_rel (code st) l ->
find_code o1 (add_ret_loc o' x) (code st) (state_stack_size st) = SOME (args, (prog, locsize)) ->
exists q,local_sim (LENGTH args) prog q /\ (no_install q /\ no_alloc q) /\
find_code o1 (add_ret_loc o' x) l (state_stack_size st) = SOME (args, (q, locsize)).
Proof.
intros Hc Hf. destruct o1 as [p|]; unfold find_code in *.
- destruct (lookup p (code st)) as [[ar e]|] eqn:E; [|discriminate].
destruct (LENGTH (add_ret_loc o' x) =? ar) eqn:El; [|discriminate]. injection Hf as <- <- <-.
destruct (Hc _ _ _ E) as (q & Hl & Sim & K). apply N.eqb_eq in El.
exists q;split;[rewrite El;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El, N.eqb_refl. reflexivity.
- destruct (bool_decide (add_ret_loc o' x = [])) eqn:Eb; [discriminate|].
destruct (LAST (add_ret_loc o' x)) as [w|loc n] eqn:Ela; [discriminate|].
destruct (n =? 0); [|discriminate].
destruct (lookup loc (code st)) as [[ar e]|] eqn:E; [|discriminate].
destruct (LENGTH (add_ret_loc o' x) =? ar + 1) eqn:El; [|discriminate]. injection Hf as <- <- <-.
destruct (Hc _ _ _ E) as (q & Hl & Sim & K). apply N.eqb_eq in El.
assert (Hne : add_ret_loc o' x <> []) by (intros H; assert (Hb : bool_decide (add_ret_loc o' x = []) = true) by (apply bool_decide_spec, H); congruence).
assert (Hfl : LENGTH (FRONT (add_ret_loc o' x)) = ar) by (pose proof (LENGTH_FRONT_succ _ Hne); lia).
exists q;split;[rewrite Hfl;exact Sim|split;[exact K|]]. rewrite Hl. cbn. rewrite El, N.eqb_refl. reflexivity.
Qed.
Local Definition nrel (cc : compile_fun) (rst rst1 : state) : Prop :=
code_rel (code rst) (code rst1) /\ domain (code rst) = domain (code rst1) /\
rst1 = tgo cc (code rst1) (compile_oracle rst) rst.

Lemma nrel_intro cc l (st s' : state) :
code s' = code st -> compile_oracle s' = compile_oracle st ->
code_rel (code st) l -> domain (code st) = domain l ->
nrel cc s' (tgo cc l (compile_oracle st) s').
Proof.
intros Hc Ho Hr Hd. unfold nrel. cbn [code tgo set_compile set_compile_oracle set_code].
rewrite Hc, Ho. auto.
Qed.

Lemma nrel_tc cc (s1 s2 : state) t k :
nrel cc s1 s2 -> nrel cc (set_termdep t (set_clock k s1)) (set_termdep t (set_clock k s2)).
Proof. intros (H1 & H2 & H3). split; [exact H1|split; [exact H2|]]. rewrite H3 at 1. reflexivity. Qed.

Lemma nrel_code cc (s1 s2 : state) : nrel cc s1 s2 -> s2 = tgo cc (code s2) (compile_oracle s1) s1.
Proof. intros (_ & _ & H). exact H. Qed.

Lemma nrel_f cc (s1 s2 : state) (f : state -> state) :
(forall s, code (f s) = code s) -> (forall s, compile_oracle (f s) = compile_oracle s) ->
(forall l' o' s, f (tgo cc l' o' s) = tgo cc l' o' (f s)) ->
nrel cc s1 s2 -> nrel cc (f s1) (f s2).
Proof.
intros Hc Ho Ht (H1 & H2 & H3). set (L := code s2) in *. rewrite H3, Ht. unfold nrel.
cbn [code tgo set_compile set_compile_oracle set_code]. rewrite Hc, Ho. auto.
Qed.

Lemma nrel_flush cc b (s1 s2 : state) : nrel cc s1 s2 -> nrel cc (flush_state b s1) (flush_state b s2).
Proof. apply nrel_f; [destruct b; reflexivity..|intros; apply tgo_flush_state]. Qed.
Lemma nrel_set_locals cc e (s1 s2 : state) : nrel cc s1 s2 -> nrel cc (set_locals e s1) (set_locals e s2).
Proof. apply nrel_f; [reflexivity..|intros; apply tgo_set_locals]. Qed.



Local Definition NI (st : state) (p : prog a) : Prop :=
no_install p /\ no_alloc p /\ no_install_code (code st) /\ no_alloc_code (code st).

Local Definition ni_goal (x : prog a * state) : Prop :=
forall l cc,
code_rel (code (snd x)) l -> domain (code (snd x)) = domain l ->
compile (snd x) = cc -> gc_fun_const_ok (gc_fun (snd x)) -> NI (snd x) (fst x) ->
exists perm',
let '(res, rst) := evaluate (fst x, set_permute perm' (snd x)) in
if bool_decide (res = SOME Error) then True else
let '(res1, rst1) := evaluate (fst x, tgo cc l (compile_oracle (snd x)) (snd x)) in
res1 = res /\ nrel cc rst rst1.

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

Ltac bd_simp :=
repeat match goal with
| |- context [@bool_decide (?u = ?v) ?d] =>
first [ replace (@bool_decide (u = v) d) with false
by (symmetry; apply Bool.not_true_iff_false; intros Hbd; apply bool_decide_spec in Hbd; discriminate)
| replace (@bool_decide (u = v) d) with true by (symmetry; apply bool_decide_spec; reflexivity) ]
end.

Ltac cs_loop :=
repeat first
[ progress bd_simp; cbn beta iota zeta
| match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with
| context [tgo] => fail
| context [evaluate] => fail
| context [match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E;
cbn [PAIR_MAP OPTION_MAP I] in *; autorewrite with tgo_db wdp
end
end ].

Ltac cs_cases :=
repeat match goal with
| E : ?X = ?v |- _ =>
lazymatch v with
| true => idtac | false => idtac | SOME _ => idtac | NONE => idtac
end;
lazymatch goal with |- context [X] => idtac end;
rewrite E; cbn beta iota zeta
end.

Ltac cs_go st stt Hsrc E1 F1 :=
rewrite (evaluate_eqn _ (set_permute _ st)), (evaluate_eqn _ (tgo _ _ _ st)); cbn [evaluate_body];
autorewrite with tgo_db wdp; cs_cases; autorewrite with tgo_db wdp;
rewrite !fix_clock_evaluate, Hsrc; fold stt; rewrite E1, ?F1;
autorewrite with tgo_db wdp; cs_cases; cbn beta iota zeta.

Ltac ni_fin :=
cbn beta iota zeta; bd_simp; cbn beta iota zeta;
first [ exact Logic.I
| match goal with |- (if ?b then True else _) => destruct b; [exact Logic.I|] end;
split; [reflexivity|]; apply nrel_intro; [cs_const|cs_const|assumption|assumption]
| split; [reflexivity|]; apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_simple st :=
exists (permute st); rewrite rm_perm;
rewrite (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)); cbn [evaluate_body];
autorewrite with tgo_db;
repeat match goal with
| |- context [match ?x with _ => _ end] =>
lazymatch x with
| context [tgo] => fail
| context [match _ with _ => _ end] => fail
| _ => let E := fresh "E" in destruct x eqn:E;
cbn [PAIR_MAP OPTION_MAP I] in *; autorewrite with tgo_db
end
end;
cbn [PAIR_MAP OPTION_MAP I];
first [ exact Logic.I
| split; [reflexivity|]; apply nrel_intro; [cs_const|cs_const|assumption|assumption] ].

Ltac ni_err st :=
exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)); cbn [evaluate_body];
autorewrite with tgo_db; bd_simp; cs_cases; autorewrite with tgo_db; ni_fin.

Ltac ni_prog :=
first [ assumption
| match goal with H : no_install ?p /\ no_alloc ?p |- _ => first [exact (proj1 H) | exact (proj2 H)] end
| match goal with H : NI _ _ |- _ =>
let Hi := fresh in let Ha := fresh in destruct H as (Hi & Ha & _);
unfold no_install, no_alloc in *; cbn [not_created_subprogs] in Hi, Ha; tauto end ].

Ltac ni_code :=
cbn [code set_var set_vars set_locals set_permute set_termdep set_clock dec_clock call_env set_stack_max
set_locals_size];
repeat (match goal with H : code ?X = code ?Y |- context [code ?X] => progress rewrite H end);
match goal with H : NI _ _ |- _ => first [ exact (proj1 (proj2 (proj2 H))) | exact (proj2 (proj2 (proj2 H))) ] end.

Ltac ni_tac :=
cbn [fst snd]; unfold NI; split; [ni_prog|split; [ni_prog|split; ni_code]].

Theorem ni_main : forall x, ni_goal x.
Proof.
intros x; induction x as [[p st] IH] using (well_founded_induction eval_lt_wf).
unfold ni_goal. intros l cc Hcr Hdom Hcomp Hgc Hni. cbn [fst snd] in *.
destruct p.
all: try (ni_simple st; fail).
 
- destruct (termdep st =? 0) eqn:Et.
{ exists (permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Et. cbn. exact Logic.I. }
set (st' := set_termdep (termdep st - 1) (set_clock (MustTerminate_limit a) st)).
assert (Hlt : eval_lt (p, st') (MustTerminate p, st))
by (unfold eval_lt, st'; cbn; apply N.eqb_neq in Et; left; lia).
destruct (IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm H]. cbn [fst snd] in H.
exists perm. rewrite (evaluate_eqn _ (set_permute perm st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
autorewrite with tgo_db. cbn [termdep set_permute]. rewrite Et.
change (set_termdep (termdep st - 1) (set_clock (MustTerminate_limit a) (set_permute perm st)))
with (set_permute perm st').
change (tgo cc l ((compile_oracle st)) (set_termdep (termdep st - 1) (set_clock (MustTerminate_limit a) st)))
with (tgo cc l ((compile_oracle st')) st').
destruct (evaluate (p, set_permute perm st')) as [r1 s1] eqn:E1.
destruct (bool_decide (r1 = SOME Error)) eqn:Eb.
{ destruct (bool_decide (r1 = SOME TimeOut)); cbn beta iota zeta; [exact Logic.I|]. rewrite Eb. exact Logic.I. }
destruct (evaluate (p, tgo cc l ((compile_oracle st')) st')) as [r2 s2] eqn:E2. destruct H as [-> Hs].
destruct (bool_decide (r1 = SOME TimeOut)); cbn beta iota zeta; [exact Logic.I|]. rewrite Eb.
split; [reflexivity|]. apply nrel_tc, Hs.
 
- rename o into ret, o0 into dest, l0 into args, o1 into hdl.
destruct (get_vars args st) as [xs|] eqn:Egv; [|ni_err st].
destruct (bad_dest_args dest args) eqn:Ebd; [ni_err st|].
destruct (find_code dest (add_ret_loc ret xs) (code st) (state_stack_size st)) as [[args1 [prog ss]]|] eqn:Efc;
[|ni_err st].
destruct (call_match st l _ _ _ _ _ _ Hcr Efc) as (prog' & Hsnd & Hnp & Efc').
destruct ret as [[rn [names [rh [l1 l2]]]]|].
2: {
destruct hdl as [hh|]; [ni_err st|].
destruct (clock st =? 0) eqn:Ec0; [ni_err st|].
set (stt := call_env args1 ss (dec_clock st)).
assert (Hlt : eval_lt (prog', stt) (Call NONE dest args NONE, st))
by (unfold eval_lt, stt, call_env, dec_clock; cbn; apply N.eqb_neq in Ec0; right; split; [reflexivity|left; lia]).
destruct (IH _ Hlt l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm1 H1]. cbn [fst snd] in H1.
change (compile_oracle stt) with (compile_oracle st) in H1.
destruct (Hsnd (set_permute perm1 stt)
ltac:(apply domain_fromList2_even) Hgc) as [perm2 H2].
rewrite set_permute_set_permute in H2.
destruct (evaluate (prog, set_permute perm2 stt)) as [r0 s1] eqn:E2.
destruct (bool_decide (r0 = SOME Error)) eqn:Eb0.
{ exists perm2. rewrite (evaluate_eqn _ (set_permute perm2 st)). cbn [evaluate_body]. autorewrite with wdp.
rewrite Egv, Ebd, Efc. bd_simp. rewrite Ec0.
change (call_env args1 ss (set_permute perm2 (dec_clock st))) with (set_permute perm2 stt). rewrite E2.
apply bool_decide_spec in Eb0. subst r0. cbn. exact Logic.I. }
destruct (evaluate (prog', set_permute perm1 stt)) as [r c1] eqn:E1.
destruct H2 as (<- & Hw & Hloc).
rewrite Eb0 in H1.
destruct (evaluate (prog', tgo cc l ((compile_oracle st)) stt)) as [r1 t1] eqn:F1. destruct H1 as [-> Hs].
destruct (bad_fun_return r0) eqn:Ebf.
{ exists perm2. rewrite (evaluate_eqn _ (set_permute perm2 st)). cbn [evaluate_body]. autorewrite with wdp.
rewrite Egv, Ebd, Efc. bd_simp. rewrite Ec0.
change (call_env args1 ss (set_permute perm2 (dec_clock st))) with (set_permute perm2 stt). rewrite E2, Ebf.
cbn beta iota zeta. rewrite (bdt (SOME (@Error a) = SOME Error) eq_refl). exact Logic.I. }
assert (Hl1 : locals s1 = locals c1) by (destruct r0 as [[]|]; cbn in Ebf; try discriminate; exact Hloc).
pose proof (permute_swap_lemma prog (set_permute perm2 stt) (permute c1)) as Hsw. rewrite E2 in Hsw.
destruct (Hsw ltac:(intros E; rewrite E in Eb0; rewrite (bdt (SOME (@Error a) = SOME Error) eq_refl) in Eb0; discriminate))
as [perm3 E3]. rewrite set_permute_set_permute, (wser_locals_perm _ _ Hw Hl1) in E3.
exists perm3. rewrite (evaluate_eqn _ (set_permute perm3 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
autorewrite with wdp tgo_db.
rewrite Egv, Ebd, Efc, Efc'. bd_simp. rewrite Ec0.
change (call_env args1 ss (set_permute perm3 (dec_clock st))) with (set_permute perm3 stt). rewrite E3.
change (call_env args1 ss (tgo cc l ((compile_oracle st)) (dec_clock st))) with (tgo cc l ((compile_oracle st)) stt).
rewrite F1, Ebf. cbn beta iota zeta. rewrite Eb0. split; [reflexivity|exact Hs]. }
 
pose proof (evaluate_eqn (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args hdl) st) as EE.
cbn [evaluate_body] in EE. rewrite Egv, Ebd, Efc in EE. cbn beta iota zeta in EE.
match type of EE with _ = (if ?b then _ else _) => destruct b eqn:Ech end; [ni_err st|]. clear EE.
destruct (cut_envs names (locals st)) as [envs|] eqn:Ecut; [|ni_err st].
destruct (clock st =? 0) eqn:Ec0; [ni_err st|].
set (stt := call_env args1 ss (push_env envs hdl (dec_clock st))).
destruct (ce_facts args1 ss envs hdl (dec_clock st)) as (Hc_code & Hc_comp & Hc_or & Hc_gc & Hc_clk & Hc_td & Hc_loc).
fold stt in Hc_code, Hc_comp, Hc_or, Hc_gc, Hc_clk, Hc_td, Hc_loc.
cbn [code compile compile_oracle gc_fun clock termdep dec_clock set_clock] in Hc_code, Hc_comp, Hc_or, Hc_gc, Hc_clk, Hc_td.
assert (Hlt : eval_lt (prog', stt) (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args hdl, st))
by (unfold eval_lt; cbn [fst snd]; rewrite Hc_clk, Hc_td; apply N.eqb_neq in Ec0; right; split; [reflexivity|left; lia]).
destruct (IH _ Hlt l cc ltac:(cbn [snd]; rewrite Hc_code; exact Hcr) ltac:(cbn [snd]; rewrite Hc_code; exact Hdom)
ltac:(cbn [snd]; rewrite Hc_comp; exact Hcomp) ltac:(cbn [snd]; rewrite Hc_gc; exact Hgc) ltac:(ni_tac)) as [perm1 H1].
cbn [fst snd] in H1. rewrite Hc_or in H1.
destruct (Hsnd (set_permute perm1 stt)
ltac:(cbn [locals set_permute]; rewrite Hc_loc; apply domain_fromList2_even)
ltac:(cbn [gc_fun set_permute]; rewrite Hc_gc; exact Hgc)) as [perm2 H2].
rewrite set_permute_set_permute in H2.
assert (Hsrc : forall P, call_env args1 ss (push_env envs hdl (set_permute (perm_cons (permute st 0) P) (dec_clock st)))
= set_permute P stt)
by (intros P; rewrite (push_env_perm_cons' envs hdl (dec_clock st) P (permute st 0) eq_refl),
call_env_set_permute; reflexivity).
destruct (evaluate (prog, set_permute perm2 stt)) as [r0 s1] eqn:E2.
destruct (bool_decide (r0 = SOME Error)) eqn:Eb0.
{ apply bool_decide_spec in Eb0. subst r0. exists (perm_cons (permute st 0) perm2).
cs_go st stt Hsrc E2 E2. ni_fin. }
destruct (evaluate (prog', set_permute perm1 stt)) as [r c1] eqn:E1.
destruct H2 as (<- & Hw & Hloc).
rewrite Eb0 in H1.
destruct (evaluate (prog', tgo cc l ((compile_oracle st)) stt)) as [r1 t1] eqn:F1. destruct H1 as [-> Hs].
assert (Hr0 : r0 <> SOME Error)
by (intros E; rewrite E in Eb0; apply Bool.not_true_iff_false in Eb0; apply Eb0, bool_decide_spec; reflexivity).
assert (Hsw : forall pp, locals s1 = locals c1 ->
exists perm4, evaluate (prog, set_permute perm4 stt) = (r0, set_permute pp c1)).
{ intros pp Hl. pose proof (permute_swap_lemma prog (set_permute perm2 stt) pp) as Hp. rewrite E2 in Hp.
destruct (Hp Hr0) as [perm4 E4]. exists perm4. rewrite set_permute_set_permute in E4. rewrite E4.
rewrite <- (wser_locals_perm _ _ Hw Hl). reflexivity. }
destruct (evaluate_clock _ _ _ _ E1) as [Hck1 Htd1]. cbn [clock termdep set_permute] in Hck1, Htd1.
destruct (evaluate_consts _ _ _ _ E1) as (Hg1 & _ & _ & _ & Hcp1 & _). cbn [gc_fun compile set_permute] in Hg1, Hcp1.
assert (HcC1 : code c1 = code st).
{ rewrite <- Hc_code. symmetry. eapply (no_install_evaluate_const_code prog' (set_permute perm1 stt) _ c1).
split; [exact E1|split; [exact (proj1 Hnp)|]]. cbn [code set_permute]. rewrite Hc_code. exact (proj1 (proj2 (proj2 Hni))). }
destruct r0 as [[x ys|x y|kk0|kk0| | |ff|]|].
+  
destruct (pop_env c1) as [q|] eqn:Ep.
2: { destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. cs_loop; ni_fin. }
assert (Hq : clock q = clock c1 /\ termdep q = termdep c1 /\ code q = code c1 /\ gc_fun q = gc_fun c1 /\
compile_oracle q = compile_oracle c1)
by (pose proof (pop_env_const _ _ Ep); pose proof (pop_env_code_gc_fun_clock _ _ Ep); tauto).
destruct Hq as (Hqc & Hqt & Hqcd & Hqg & Hqo).
assert (Hcq : compile q = compile c1) by (unfold pop_env in Ep; destruct (stack c1) as [|[? ? ? [[? ?]|]] ?]; try discriminate; injection Ep as <-; reflexivity).
assert (Hlt3 : eval_lt (rh, set_vars rn ys q) (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args hdl, st)).
{ unfold eval_lt, set_vars; cbn [fst snd clock termdep set_locals]. rewrite Hqc, Hqt, Htd1, Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right; split; [reflexivity|left; lia]. }
destruct Hs as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt3 (code t1) cc ltac:(cbn [snd code set_vars set_locals]; rewrite Hqcd; exact Hr1)
ltac:(cbn [snd code set_vars set_locals]; rewrite Hqcd; exact Hd1)
ltac:(cbn [snd compile set_vars set_locals]; rewrite Hcq, <- Hcp1, Hc_comp; exact Hcomp)
ltac:(cbn [snd gc_fun set_vars set_locals]; rewrite Hqg, <- Hg1, Hc_gc; exact Hgc) ltac:(ni_tac)) as [perm3 H3].
cbn [fst snd] in H3. change (compile_oracle (set_vars rn ys q)) with (compile_oracle q) in H3. rewrite Hqo in H3.
destruct (Hsw perm3 Hloc) as [perm4 E4].
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all: try (ni_fin; fail).
all: exact H3.
+  
destruct hdl as [[n0 [h [l3 l4]]]|].
2: { destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs]. }
assert (Hlt3 : eval_lt (h, set_var n0 y c1) (Call (SOME (rn, (names, (rh, (l1, l2))))) dest args (SOME (n0, (h, (l3, l4)))), st)).
{ unfold eval_lt, set_var; cbn [fst snd clock termdep set_locals]. rewrite Htd1, Hc_td.
rewrite Hc_clk in Hck1. apply N.eqb_neq in Ec0. right; split; [reflexivity|left; lia]. }
destruct Hs as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt3 (code t1) cc ltac:(cbn [snd code set_var set_locals]; exact Hr1)
ltac:(cbn [snd code set_var set_locals]; exact Hd1)
ltac:(cbn [snd compile set_var set_locals]; rewrite <- Hcp1, Hc_comp; exact Hcomp)
ltac:(cbn [snd gc_fun set_var set_locals]; rewrite <- Hg1, Hc_gc; exact Hgc) ltac:(ni_tac)) as [perm3 H3].
cbn [fst snd] in H3. change (compile_oracle (set_var n0 y c1)) with (compile_oracle c1) in H3.
destruct (Hsw perm3 Hloc) as [perm4 E4].
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1.
rewrite Ht1. autorewrite with tgo_db wdp. cs_cases. cs_loop. all: try (ni_fin; fail).
all: exact H3.
+  
exists (perm_cons (permute st 0) perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
exists (perm_cons (permute st 0) perm2). cs_go st stt Hsrc E2 F1. ni_fin.
+  
destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
destruct (Hsw (permute c1) Hloc) as [perm4 E4]. rewrite rm_perm in E4.
exists (perm_cons (permute st 0) perm4). cs_go st stt Hsrc E4 F1. bd_simp. cbn beta iota zeta.
split; [reflexivity|exact Hs].
+  
exfalso; apply Hr0; reflexivity.
+  
exists (perm_cons (permute st 0) perm2). cs_go st stt Hsrc E2 F1. ni_fin.
 
- destruct (IH (p1, st) ltac:(unfold eval_lt; cbn; lia) l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm1 H1]. cbn [fst snd] in H1.
destruct (evaluate (p1, set_permute perm1 st)) as [r1 s1] eqn:E1.
destruct (bool_decide (r1 = SOME Error)) eqn:Eb1.
{ exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)). cbn [evaluate_body]. rewrite fix_clock_evaluate, E1.
apply bool_decide_spec in Eb1. subst r1. cbn. exact Logic.I. }
destruct (evaluate (p1, tgo cc l ((compile_oracle st)) st)) as [r1' t1] eqn:F1. destruct H1 as [-> Hs1].
destruct (bool_decide (r1 = NONE)) eqn:En.
+ apply bool_decide_spec in En. subst r1.
destruct (evaluate_clock _ _ _ _ E1) as [Hck Htd]. cbn [clock termdep set_permute] in Hck, Htd.
destruct (evaluate_consts _ _ _ _ E1) as (Hg1 & _ & _ & _ & Hc1 & _). cbn [gc_fun compile set_permute] in Hg1, Hc1.
assert (HcS1 : code s1 = code st).
{ symmetry. apply (no_install_evaluate_const_code p1 (set_permute perm1 st) NONE s1).
split; [exact E1|split; [|exact (proj1 (proj2 (proj2 Hni)))]].
destruct Hni as (Hi & _). unfold no_install in *. cbn [not_created_subprogs] in Hi. tauto. }
assert (Hlt : eval_lt (p2, s1) (Seq p1 p2, st)).
{ unfold eval_lt; cbn [fst snd psize]. right. split; [exact Htd|].
destruct (N.lt_ge_cases (clock s1) (clock st)); [left; exact H|right; split; lia]. }
destruct Hs1 as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt (code t1) cc Hr1 Hd1 ltac:(cbn [snd]; rewrite <- Hc1; exact Hcomp) ltac:(cbn [snd]; rewrite <- Hg1; exact Hgc) ltac:(ni_tac))
as [perm2 H2]. cbn [fst snd] in H2.
pose proof (permute_swap_lemma p1 (set_permute perm1 st) perm2) as Hsw. rewrite E1 in Hsw.
destruct (Hsw ltac:(discriminate)) as [perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite (evaluate_eqn _ (set_permute perm3 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite !fix_clock_evaluate, E3, F1. rewrite (bdt (@NONE (result a) = NONE) eq_refl).
rewrite <- Ht1 in H2. exact H2.
+ exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite !fix_clock_evaluate, E1, F1, En. rewrite Eb1. split; [reflexivity|exact Hs1].
 
- destruct (get_var n st) as [x|] eqn:Ex;
[|exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_get_var, Ex; ni_fin].
destruct (get_var_imm r st) as [y|] eqn:Ey;
[|exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_get_var, tgo_get_var_imm, Ex, Ey; ni_fin].
destruct (word_cmp c0 x y) as [[]|] eqn:Ew;
[| |exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_get_var, tgo_get_var_imm, Ex, Ey, Ew; ni_fin].
+ destruct (IH (p1, st) ltac:(unfold eval_lt; cbn; lia) l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm H]. cbn [fst snd] in H.
exists perm. rewrite (evaluate_eqn _ (set_permute perm st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite tgo_get_var, tgo_get_var_imm, sp_get_var, sp_get_var_imm, Ex, Ey, Ew. exact H.
+ destruct (IH (p2, st) ltac:(unfold eval_lt; cbn; lia) l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm H]. cbn [fst snd] in H.
exists perm. rewrite (evaluate_eqn _ (set_permute perm st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite tgo_get_var, tgo_get_var_imm, sp_get_var, sp_get_var_imm, Ex, Ey, Ew. exact H.
 
- destruct (cut_state (s, LN) st) as [stt|] eqn:Ecs;
[|exists (permute st); rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st));
cbn [evaluate_body]; rewrite tgo_cut_state, Ecs; ni_fin].
destruct (cut_state_const _ _ _ Ecs) as [env ->].
assert (Hlt1 : eval_lt (p, set_locals env st) (Loop s p s0, st)) by (unfold eval_lt; cbn; lia).
destruct (IH _ Hlt1 l cc Hcr Hdom Hcomp Hgc ltac:(ni_tac)) as [perm1 H1]. cbn [fst snd] in H1.
change (compile_oracle (set_locals env st)) with (compile_oracle st) in H1.
destruct (evaluate (p, set_permute perm1 (set_locals env st))) as [r1 s1] eqn:E1.
assert (Hrun : forall perm, cut_state (s, LN) (set_permute perm st) = SOME (set_permute perm (set_locals env st)))
by (intros perm; rewrite sp_cut_state, Ecs; reflexivity).
destruct (bool_decide (r1 = SOME Error)) eqn:Eb1.
{ apply bool_decide_spec in Eb1. subst r1. exists perm1.
rewrite (evaluate_eqn _ (set_permute perm1 st)). cbn [evaluate_body]. rewrite Hrun, fix_clock_evaluate, E1.
cbn [cont_loop]. destruct (bool_decide (SOME Error = SOME (Break 0))) eqn:Ebb; cbn beta iota zeta.
- apply bool_decide_spec in Ebb. discriminate.
- cbn [exit_loop]. rewrite (bdt (@SOME (result a) Error = SOME Error) eq_refl). exact Logic.I. }
destruct (evaluate (p, tgo cc l ((compile_oracle st)) (set_locals env st))) as [r1' t1] eqn:F1.
destruct H1 as [-> Hs1].
assert (Htrun : cut_state (s, LN) (tgo cc l ((compile_oracle st)) st) =
SOME (tgo cc l ((compile_oracle st)) (set_locals env st)))
by (rewrite tgo_cut_state, Ecs; reflexivity).
destruct (cont_loop r1) eqn:Ecl.
+ destruct (clock s1 =? 0) eqn:Ec0.
* exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E1, F1, Ecl.
assert (Hck : clock t1 = clock s1) by (rewrite (nrel_code _ _ _ Hs1); reflexivity).
rewrite Hck, Ec0. cbn beta iota zeta.
destruct (bool_decide (SOME TimeOut = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. apply nrel_flush, Hs1.
* destruct (evaluate_clock _ _ _ _ E1) as [Hck Htd]. cbn [clock termdep set_permute set_locals] in Hck, Htd.
destruct (evaluate_consts _ _ _ _ E1) as (Hg1 & _ & _ & _ & Hc1 & _).
cbn [gc_fun compile set_permute set_locals] in Hg1, Hc1.
assert (HcS1 : code s1 = code st).
{ symmetry. apply (no_install_evaluate_const_code p (set_permute perm1 (set_locals env st)) r1 s1).
split; [exact E1|split; [|exact (proj1 (proj2 (proj2 Hni)))]].
destruct Hni as (Hi & _). unfold no_install in *. cbn [not_created_subprogs] in Hi. tauto. }
assert (Hlt2 : eval_lt (Loop s p s0, dec_clock s1) (Loop s p s0, st)).
{ unfold eval_lt, dec_clock; cbn [fst snd clock termdep set_clock]. apply N.eqb_neq in Ec0. right; split; [exact Htd|left; lia]. }
destruct Hs1 as (Hr1 & Hd1 & Ht1).
destruct (IH _ Hlt2 (code t1) cc Hr1 Hd1 ltac:(cbn [snd dec_clock compile set_clock]; rewrite <- Hc1; exact Hcomp)
ltac:(cbn [snd dec_clock gc_fun set_clock]; rewrite <- Hg1; exact Hgc) ltac:(ni_tac)) as [perm2 H2].
cbn [fst snd] in H2.
pose proof (permute_swap_lemma p (set_permute perm1 (set_locals env st)) perm2) as Hsw. rewrite E1 in Hsw.
destruct (Hsw ltac:(intros ->; discriminate)) as [perm3 E3]. rewrite set_permute_set_permute in E3.
exists perm3. rewrite (evaluate_eqn _ (set_permute perm3 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E3, F1, Ecl.
assert (Hck1 : clock t1 = clock s1) by (rewrite Ht1; reflexivity).
change (clock (set_permute perm2 s1)) with (clock s1). rewrite Hck1, Ec0. unfold STOP.
change (dec_clock (set_permute perm2 s1)) with (set_permute perm2 (dec_clock s1)).
rewrite Ht1, tgo_dec_clock. exact H2.
+ destruct (bool_decide (r1 = SOME (Break 0))) eqn:Ebr.
* exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E1, F1, Ecl, Ebr.
rewrite (nrel_code _ _ _ Hs1). rewrite tgo_cut_state.
destruct (cut_state (s0, LN) s1) as [s2|] eqn:Ecs2; cbn [OPTION_MAP].
-- destruct (cut_state_const _ _ _ Ecs2) as [env2 ->]. cbn beta iota zeta.
destruct (bool_decide (@NONE (result a) = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite <- tgo_set_locals, <- (nrel_code _ _ _ Hs1). apply nrel_set_locals, Hs1.
-- cbn beta iota zeta. destruct (bool_decide (SOME (@Error a) = SOME Error)); [exact Logic.I|].
split; [reflexivity|]. rewrite <- (nrel_code _ _ _ Hs1). exact Hs1.
* exists perm1. rewrite (evaluate_eqn _ (set_permute perm1 st)), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
rewrite Hrun, Htrun, !fix_clock_evaluate, E1, F1, Ecl, Ebr. cbn beta iota zeta.
destruct (bool_decide (exit_loop r1 = SOME Error)); [exact Logic.I|]. split; [reflexivity|exact Hs1].
 
- exists (permute st). rewrite rm_perm, (evaluate_eqn _ st), (evaluate_eqn _ (tgo _ _ _ st)). cbn [evaluate_body].
cbn [code tgo set_compile set_compile_oracle set_code]. rewrite <- Hdom, tgo_set_var.
destruct (classical_dec _); ni_fin.
 
- exfalso. destruct Hni as (Hi & _). unfold no_install in Hi. cbn [not_created_subprogs] in Hi. exact (Hi eq_refl).
Qed.

Lemma tgo_self l (s : state) : tgo (compile s) l (compile_oracle s) s = set_code l s.
Proof. destruct s; reflexivity. Qed.

 
Theorem no_install_no_alloc_compile_single_correct : forall (prog : prog a) (st : state) l,
code_rel (code st) l /\ no_install prog /\ no_alloc prog /\
no_install_code (code st) /\ no_alloc_code (code st) /\
domain (code st) = domain l /\ gc_fun_const_ok (gc_fun st) ->
exists perm',
let '(res, rst) := evaluate (prog, set_permute perm' st) in
if bool_decide (res = SOME Error) then True else
let '(res1, rst1) := evaluate (prog, set_code l st) in
res1 = res /\ code_rel (code rst) (code rst1) /\ domain (code rst) = domain (code rst1) /\
rst1 = set_code (code rst1) rst.
Proof.
intros prog st l (Hcr & Hi & Ha & Hic & Hac & Hd & Hg).
destruct (ni_main (prog, st) l (compile st) Hcr Hd eq_refl Hg (conj Hi (conj Ha (conj Hic Hac)))) as [perm H].
exists perm. cbn [fst snd] in H. rewrite tgo_self in H.
destruct (evaluate (prog, set_permute perm st)) as [res rst] eqn:E.
destruct (bool_decide (res = SOME Error)); [exact Logic.I|].
destruct (evaluate (prog, set_code l st)) as [res1 rst1]. destruct H as (-> & H1 & H2 & H3).
split; [reflexivity|split; [exact H1|split; [exact H2|]]].
destruct (evaluate_consts _ _ _ _ E) as (_ & _ & _ & _ & Hc & _). cbn [compile set_permute] in Hc.
rewrite Hc, tgo_self in H3. exact H3.
Qed.

 
Theorem panLang_compile_word_to_word_thm : forall (st : state) l start,
code_rel (code st) l /\ no_install_code (code st) /\ no_alloc_code (code st) /\ no_mt_code (code st) /\
domain (code st) = domain l /\ gc_fun_const_ok (gc_fun st) ->
exists perm' (clk : N),
let prog := Call NONE (SOME start) [0] NONE in
let '(res, rst) := evaluate (prog, set_permute perm' st) in
if bool_decide (res = SOME Error) then True else
let '(res1, rst1) := evaluate (prog, set_code l st) in
res1 = res /\ clock rst1 = clock rst /\ ffi rst1 = ffi rst /\ stack_max rst1 = stack_max rst.
Proof.
intros st l start (Hcr & Hic & Hac & _ & Hd & Hg).
assert (Hi : no_install (@Call a NONE (SOME start) [0] NONE))
by (unfold no_install; cbn [not_created_subprogs]; repeat split; discriminate).
assert (Ha : no_alloc (@Call a NONE (SOME start) [0] NONE))
by (unfold no_alloc; cbn [not_created_subprogs]; repeat split; discriminate).
destruct (no_install_no_alloc_compile_single_correct (Call NONE (SOME start) [0] NONE) st l
(conj Hcr (conj Hi (conj Ha (conj Hic (conj Hac (conj Hd Hg))))))) as [perm H].
exists perm, 0. cbv zeta.
destruct (evaluate (Call NONE (SOME start) [0] NONE, set_permute perm st)) as [res rst].
destruct (bool_decide (res = SOME Error)); [exact Logic.I|].
destruct (evaluate (Call NONE (SOME start) [0] NONE, set_code l st)) as [res1 rst1].
destruct H as (-> & _ & _ & H3). rewrite H3. split; [reflexivity|]. repeat split.
Qed.

End Correct.
End Qb8N.

Module QdNh.
 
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
Import Qbd2 QaTg QcKn Qb8N.
Section Meter.
Context {c F:Type}.
Lemma pay_ticks n p q k: @local_sim 64 c F n p q ->
@local_sim 64 c F n (QaV2.wticks k p)(QaV2.wticks k q).
Proof.
intros M;induction k;[exact M|]. intros st Local G.
destruct (clock st =? 0)eqn:Z.
- exists (permute st);rewrite rm_perm.
cbn[QaV2.wticks];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z.
cbn beta iota zeta;rewrite bool_decide_eq_false_2 by discriminate.
rewrite bool_decide_eq_false_2 by discriminate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Z;cbn beta iota zeta.
repeat split;auto;try apply word_state_eq_rel_refl.
- destruct(IHk(dec_clock st) Local G)as[pr R];exists pr.
assert(Step:forall (s:wordSem.state 64 c F) b,(clock s=?0)=false ->
evaluate(Seq Tick b,s)=evaluate(b,dec_clock s)).
{ intros s b E. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite E;reflexivity. }
cbn [QaV2.wticks]. rewrite !Step by exact Z. exact R.
Qed.
End Meter.

Lemma list_charges (l:list(N*(N*prog 64))):charges(fromAList l)(fromAList(List.map wmeter l)).
Proof.
unfold charges;intro i;rewrite !lookup_fromAList.
induction l as [|[j [n p]] l IH];[reflexivity|].
cbn [List.map wmeter ALOOKUP]. destruct(decide(j=i));subst;auto.
Qed.
Lemma domains u v:charges u v -> domain u=domain v.
Proof.
intros M;apply set_ext;intro i;rewrite !domain_lookup,M.
destruct(lookup i u)as[[n p]|];cbn;split;intros[? E];try discriminate;eauto.
Qed.
Lemma charge_rel {c F} u v x y:charges u x -> charges v y ->
word_to_wordProof.code_rel u v -> no_install_code y -> no_alloc_code y ->
@Qb8N.code_rel 64 c F x y.
Proof.
intros U V R I A i n p E. rewrite U in E.
destruct(lookup i u)as[[j b]|]eqn:B;try discriminate;injection E as <- <-.
destruct(R i _ B)as(col&t&k&alg&cfg&K).
set(q:=SND(SND(compile_single t k alg cfg ((i,(j,b)),col)))).
change (lookup i v=Some(j,q)) in K.
assert(H:lookup i y=Some(j,QaV2.wticks(bill i)q))by(rewrite V,K;reflexivity).
eexists;split;[exact H|]. split;[|split;[eapply I|eapply A];exact H].
apply pay_ticks. intros st L G. exact(csl_cor t k alg cfg i col b j q st eq_refl L G).
Qed.
End QdNh.

Module Qc8p.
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
Lemma entry_safe start :
no_alloc (@wordLang.Call 64 None (Some start) [0] None) /\
no_install (@wordLang.Call 64 None (Some start) [0] None).
Proof. unfold no_alloc,no_install; cbn [not_created_subprogs]; repeat split; discriminate. Qed.
Import QbhU QdNh Qcif QaTg QcKn.
Theorem optimized_word_run {c F} wconf co col optimized (s : wordSem.state 64 c F) start k r u :
word_to_word.compile wconf co FrontendWords.words=(col,optimized) ->
no_install_code (fromAList(List.map wmeter optimized)) -> no_alloc_code (fromAList(List.map wmeter optimized)) ->
wordSem.code s=fromAList front_words -> wordSem.stack s=[] -> gc_fun_const_ok (gc_fun s) ->
let p:=@wordLang.Call 64 None (Some start) [0] None in
evaluate (p,set_clock k s)=(r,u) -> r<>Some Error ->
exists v, evaluate (p,set_clock k (set_code (fromAList (List.map wmeter optimized)) s))=(r,v) /\
clock v=clock u /\ ffi v=ffi u /\ stack_max v=stack_max u.
Proof.
intros compiled IT AT source empty gc p run ok.
assert (Hi : no_install_code (fromAList front_words)) by (rewrite <-front_eq; apply loop_to_wordProof.loop_compile_no_install_code).
assert (Ha : no_alloc_code (fromAList front_words)) by (rewrite <-front_eq; apply loop_to_wordProof.loop_compile_no_alloc_code).
assert (Hm : no_mt_code (fromAList front_words)) by (rewrite <-front_eq; apply loop_to_wordProof.loop_compile_no_mt_code).
assert (HU : no_mt_code (fromAList FrontendWords.words)) by (rewrite <-words_eq; apply loop_to_wordProof.loop_compile_no_mt_code).
pose proof (no_mt_code_rel_ext _ _ (conj HU (code_rel_ext_word_to_word _ _ _ _ _ compiled))) as U.
pose proof (@charge_rel c F _ _ _ _ (list_charges FrontendWords.words) (list_charges optimized) U IT AT) as R.
assert(dom:domain(fromAList front_words)=domain(fromAList(List.map wmeter optimized))).
{ unfold front_words;rewrite <-(domains _ _ (list_charges FrontendWords.words)),<-(domains _ _ (list_charges optimized)).
exact (optimized_domains _ _ _ _ _ compiled). }
destruct (Qb8N.panLang_compile_word_to_word_thm (set_clock k s) (fromAList (List.map wmeter optimized)) start) as (perm & ignored & H).
{ cbn [code set_clock gc_fun]; rewrite source; repeat (split; [assumption|]); exact gc. }
cbv zeta in H; fold p in H.
pose proof (permute_swap_lemma3 p (set_clock k s) perm) as swap; rewrite run in swap.
destruct swap as (perm' & stack' & permuted & _).
{ split; [exact ok|]. cbn [code set_clock wordSem.stack]; rewrite empty,source.
repeat split; try assumption; first [apply (proj1 (entry_safe start))|apply (proj2 (entry_safe start))]. }
rewrite permuted in H. destruct (bool_decide (r=Some Error)) eqn:err; [apply bool_decide_spec in err; contradiction|].
change (set_clock k (set_code (fromAList (List.map wmeter optimized)) s)) with (set_code (fromAList (List.map wmeter optimized)) (set_clock k s)).
destruct (evaluate (p,set_code (fromAList (List.map wmeter optimized)) (set_clock k s))) as [r' v] eqn:target.
destruct H as (-> & clocks & trace & depth). exists v; auto.
Qed.
End Qc8p.

Module Qc8q.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.



Import Qbd2 QaTg QbyA.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false measured_words=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY (fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions (reg_count ac-(5+LENGTH (avoid_regs ac))) prg) measured_words.
Proof. vm_compute;reflexivity. Qed.
End Qc8q.

Module Qc8r.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.






Import Qbvg QcKn Qc8q QbyA QaTg QbhT Qcig QctW.
Lemma measured_memory_conventions :
code.no_install_code (fromAList measured_words) /\ code.no_alloc_code (fromAList measured_words).
Proof.
destruct optimized_memory_conventions as [I A].
split; intros i k p H;rewrite (loaded i) in H;
destruct (sptree.lookup i(fromAList WordPipeline.optimized))as[[j q]|]eqn:E;try discriminate;
injection H as <- <-.
- specialize(I i j q E);induction (Qbd2.bill i);[exact I|].
unfold wordConvs.no_install in *;cbn [wticks QaV2.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
- specialize(A i j q E);induction (Qbd2.bill i);[exact A|].
unfold wordConvs.no_alloc in *;cbn [wticks QaV2.wticks wordConvs.not_created_subprogs];repeat split;try discriminate;assumption.
Qed.
Lemma raw_stack_length {c F} co (s:stackSem.state 64 c F) :
LENGTH (stackSem.stack (QaV2.guest_raw_input co s))=LENGTH (stackSem.stack s).
Proof. reflexivity. Qed.
Lemma installed_safe_for_space input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) k r u :
let w:=compiled_word_start input ms in
let call:=wordLang.Call None (Some bvl_to_bvi.InitGlobals_location) [0] None in
wordSem.evaluate (call,wordSem.set_clock k w)=(r,u) ->
r<>Some wordSem.Error -> r<>Some wordSem.TimeOut ->
wordSem.word_lang_safe_for_space w bvl_to_bvi.InitGlobals_location.
Proof.
intros w call E NE NT ck res t HE.
assert (good:res<>Some wordSem.Error).
{ intros ->;apply NE;eapply word_results_agree;[exact E|exact NT|exact HE|discriminate]. }
pose proof (word_depthProof.max_depth_Call_NONE bvl_to_bvi.InitGlobals_location [0] (wordSem.set_clock ck w) res t (fromAList measured_words)
(conj HE (conj good (sptree.subspt_refl (fromAList measured_words))))) as HM.
destruct measured_memory_conventions as [NI NA].
pose proof (call_limits_constant w _ ck _ _ HE NI NA) as C.
change (is_true (backendProps.option_le (wordSem.stack_max t)
(OPTION_MAP2 MAX (Some 1) (OPTION_MAP2 N.add (Some 1)
(word_depth.max_depth (wordSem.state_stack_size w) (word_depth.full_call_graph bvl_to_bvi.InitGlobals_location (fromAList measured_words))))))) in HM.
assert (frames : wordSem.state_stack_size w=word_to_stack.stack_frame_size (fst (snd Stack.stackResult))).
{ unfold w,compiled_word_start; eapply pan_to_targetProof.initial_stack_frames;[exact stack_result_eq|reflexivity]. }
rewrite frames,full_graph,Maximum.maximum_eq in HM.
change (is_true (backendProps.option_le (wordSem.stack_max t) (Some 539))) in HM.
destruct (finite_stack_max _ HM) as (m & Em & Bm).
exists m;split;[exact Em|]. rewrite C.
change (m<=LENGTH(stackSem.stack (QaV2.guest_raw_input stack_oracle (allocated_start input ms)))).
rewrite raw_stack_length, <- (proj2 (proj2 (installed_limits input ms R))).
change (m<=2097104). clear -Bm;lia.
Qed.
End Qc8r.

Module QctX.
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
Import Qb1r.

 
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
End QctX.

Module Qcih.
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

Section Count.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition facts:=num_map(option(word 64)).
Definition read (a:facts) r:=match lookup r a with Some v=>v|None=>None end.
Definition agrees a s:=forall r w,read a r=Some w ->wordSem.get_var r s=Some(Word w).
Definition update (a:facts) r (v:option(word 64)):=insert r v a.
Lemma agrees_write a s r (x:word_loc 64) v:agrees a s ->(forall w,v=Some w ->x=Word w) ->
agrees(update a r v)(wordSem.set_var r x s).
Proof.
intros A V i w H;unfold read,update in H;rewrite lookup_insert in H.
change(lookup i (insert r x (wordSem.locals s))=Some(Word w)).
rewrite lookup_insert;destruct(decide(i=r));[rewrite(V _ H);reflexivity|exact(A i w H)].
Qed.
Fixpoint moves (a:facts)(ms:list(N*N)):facts:=
match ms with nil=>a|(dst,src)::rest=>update(moves a rest) dst (read a src) end.
Lemma agrees_move a s ms vs:agrees a s ->wordSem.get_vars(MAP SND ms)s=Some vs ->
agrees(moves a ms)(wordSem.set_vars(MAP FST ms)vs s).
Proof.
intros A;revert vs;induction ms as[|[d r]ms IH];intros vs G.
- injection G as <-;exact A.
- cbn[MAP SND wordSem.get_vars]in G.
destruct(wordSem.get_var r s)as[x|]eqn:X;[|discriminate].
destruct(wordSem.get_vars _ s)as[ys|]eqn:Y;[|discriminate].
injection G as <-;cbn[moves];apply(agrees_write _ (wordSem.set_vars(MAP FST ms)ys s) d x).
+ exact(IH _ eq_refl).
+ intros w E;rewrite(A _ _ E)in X;congruence.
Qed.
End Count.
End Qcih.

Module QcKo.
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

Import Qcih.
Section Count.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Lemma unknown s:agrees LN s.
Proof. intros r w H;unfold read in H;rewrite lookup_LN in H;discriminate. Qed.
Definition effect (a:facts) (i:asm.inst 64):facts:=
match i with
|asm.Const r w=>update a r (Some w)
|Arith(Binop op d r (Imm w))=>update a d (match read a r with Some x=>wordLang.word_op op [x;w]|_=>None end)
|Arith(Binop _ d _ _)|Arith(asm.Shift _ d _ _)|Mem asm.Load d _=>update a d None
|_=>LN end.
Lemma effect_sound a i s u:agrees a s ->wordSem.inst i s=Some u ->agrees(effect a i)u.
Proof.
intros A E;destruct i as[|r w|z|op r [b w]|];try apply unknown.
- injection E as <-;apply agrees_write;[assumption|congruence].
- destruct z as[op d r ri|sh d r ri| | | | | |];try apply unknown.
+ destruct ri as[j|w]. all:cbn[effect];cbn[wordSem.inst]in E;unfold wordSem.assign in E;
destruct(wordSem.word_exp _ _)eqn:U;[injection E as <-|discriminate];apply agrees_write;try assumption;try congruence.
intros y Y;destruct(read a r)as[x|]eqn:R;[|discriminate].
cbn[wordSem.word_exp MAP]in U;rewrite(A _ _ R)in U.
cbn[wordSem.the_words]in U;rewrite Y in U;inversion U;reflexivity.
+ cbn[wordSem.inst]in E;unfold wordSem.assign in E.
destruct(wordSem.word_exp _ _);[injection E as <-|discriminate].
cbn[effect];apply agrees_write;[exact A|congruence].
- destruct op;try apply unknown.
cbn[wordSem.inst]in E;destruct(wordSem.word_exp _ _)as[[v|]|];try discriminate.
destruct(wordSem.mem_load _ _);[injection E as <-|discriminate].
cbn[effect];apply agrees_write;[exact A|congruence].
Qed.
End Count.
End QcKo.

Module QctY.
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

Import Qcih.
Import QcKo.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.
Section Count.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition out:=option(wordSem.result 64).
Fixpoint follow (a:facts) p:option(out*facts):=
match p with
|wordLang.Seq b c=>match follow a b with Some(None,m)=>follow m c|z=>z end
|wordLang.Move _ l=>Some(None,moves a l)
|wordLang.Inst i=>Some(None,effect a i)
|wordLang.Tick=>Some(None,a)
|wordLang.Get d _|wordLang.OpCurrHeap _ d _=>Some(None,update a d None)
|wordLang.Continue n=>Some(Some(wordSem.Continue n),a)
|wordLang.Break n=>Some(Some(wordSem.Break n),a)
|wordLang.If cmp j (Reg k) b c=>
match read a j,read a k with
|Some v,Some w=>match wordSem.word_cmp cmp (Word v)(Word w)with
|Some true=>follow a b|Some false=>follow a c|None=>None end
|_,_=>None end
|_=>None end.
Lemma follows p a s r m t u:follow a p=Some(r,m) ->agrees a s ->
wordSem.evaluate(p,s)=(t,u) ->t<>Some wordSem.Error ->t<>Some wordSem.TimeOut ->t=r /\ agrees m u.
Proof.
revert a s r m t u;induction p using wordConvs.prog_nested_ind;
intros fa st rr mm res0 uu Check A E NE NT;cbn[follow]in Check;try discriminate Check.
all:try solve[rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E;
injection Check as <- <-;injection E as <- <-;auto].
all:try (injection Check as <- <-;rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body]in E).
all:try solve[destruct(wordSem.clock st=?0);injection E as <- <-;[contradiction|split;[reflexivity|exact A]]].
all:try solve[destruct(wordSem.inst _ _)eqn:I;injection E as <- <-;[split;[reflexivity|eapply effect_sound;eassumption]|contradiction]].
all:try solve[destruct(ALL_DISTINCT _)eqn:D;[destruct(wordSem.get_vars _ _)eqn:G|];injection E as <- <-;try contradiction;split;[reflexivity|eapply agrees_move;eassumption]].
all:try solve[lazymatch type of E with context[match ?o with Some _=>_ |None=>_ end]=>destruct o end;injection E as <- <-;try contradiction;split;[reflexivity|apply agrees_write;[assumption|congruence]]].
- rewrite wev_seq in E.
destruct(follow fa p1)as[[[v|] b]|]eqn:L;try discriminate Check;
destruct(wordSem.evaluate(p1,st))as[res1 st1]eqn:B;
assert(G:res1<>Some wordSem.Error /\ res1<>Some wordSem.TimeOut)by
(split;intros ->;cbn in E;injection E as <- _;contradiction);
destruct(IHp1 _ _ _ _ _ _ L A B (proj1 G)(proj2 G))as[-> P].
+ cbn in E;injection E as <- <-;injection Check as <- <-;auto.
+ rewrite bool_decide_eq_true_2 in E by reflexivity;eapply IHp2;eassumption.
- destruct ri as[k|];[|discriminate Check].
lazymatch type of Check with context[match read fa ?j with _=>_ end]=>destruct(read fa j)eqn:X end;[|discriminate Check].
destruct(read fa k)eqn:Y;[|discriminate Check].
rewrite wordSem.evaluate_eqn in E;cbn[wordSem.evaluate_body wordSem.get_var_imm]in E.
rewrite(A _ _ X),(A _ _ Y)in E.
destruct(wordSem.word_cmp _ _ _)as[[]|]eqn:D;[eapply IHp1|eapply IHp2|discriminate Check];eassumption.
Qed.
End Count.
End QctY.

Module QctZ.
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

Import Qcih.
Import QcKo QctY.
Section Count.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition knows a i :=match read a 2 with Some w=>w2n w=?i|_=>false end.
Definition at_round (i:N):facts:=update LN 2 (Some(n2w i)).
Definition advances i p:bool:=
match follow (at_round i) p with
|Some(Some(wordSem.Continue 0),m)=> (i<?24)&&knows m (i+1)
|Some(Some(wordSem.Break 0),_)=>i=?24
|_=>false end.
Definition ready names p:=match lookup 2 (names:num_map unit) with
|Some _=>List.forallb (fun i=>advances (N.of_nat i) p) (List.seq O 25)
|None=>false end.
Fixpoint counted a p:bool:=match p with
|wordLang.Seq b c=>match b with
|wordLang.Loop names body _=>knows a 0 && ready names body
|_=>match follow a b with Some(None,m)=>counted m c|_=>false end end
|_=>false end.
End Count.

Definition permutation:=match List.find(fun e=>fst e=?156) WordPipeline.optimized with
|Some(_,(_,p))=>p|_=>wordLang.Skip end.
Lemma rounds_checked:counted LN permutation=true.
Proof. vm_compute;reflexivity. Qed.
End QctZ.

Module QbmA.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.

 
Definition C:N:=64.
Definition rates3:Type:=(N*N*N)%type.
Definition charge (z:rates3) (r e:N) :=
N.max (snd z) (N.max (fst(fst z)+r-C) (snd(fst z)+e-C))-1.
Definition levy(i:N):N:=0.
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

Import QaTg.

Definition local(i:N):=if i=?156 then 1100 else if (i <? 64) || (i =? 90) || (i =? 91) then 0 else 2.
Definition pair {a} x i (p:wordLang.prog a):=let f:=fee (local i) x p in let k:=2*levy i in (k+f C 0 0 0 0,k+f 0 C 0 0 0,k+f 0 0 0 0 0).
Definition improve (a:option N->rates3):option N->rates3:=
let m:=fromAList(List.map(fun t=>(fst t,pair a (fst t) (snd(snd t))))QaTg.measured_words) in
fun d=>match d with Some i=>match lookup i m with Some z=>z|None=>(0,0,0) end|None=>(8192,8192,8192) end.
Fixpoint rates (n:nat):option N->rates3:=match n with O=>fun _=>(0,0,0) | Datatypes.S k=>improve (rates k) end.
Definition final_table:=Eval vm_compute in let a:=rates 25 in fromAList(List.map(fun t=>(fst t,pair a (fst t) (snd(snd t))))QaTg.measured_words).
Definition premium (d:option N):rates3:=match d with Some i=>match lookup i final_table with Some z=>z|None=>(0,0,0) end|None=>(8192,8192,8192) end.
Import QctZ QctY.
Definition loop_view (p:wordLang.prog 64):=match p with wordLang.Loop n q e=>Some(n,q,e)|_=>None end.
Fixpoint checked_path a (p:wordLang.prog 64) r e c b k:bool:=match p with
|wordLang.Seq x y=>let post:=fee 1100 premium y r e c b k in
match loop_view x with
|Some(n,q,_)=>let v:=fee 1100 premium q r e 0 post 0 in
knows a 0 && ready n q && (fee 1100 premium q r e v post v<=?v) &&
checked 1100 premium q r e v post v && checked 1100 premium y r e c b k
|None=>checked 1100 premium x r e c b post &&
match follow a x with Some(None,m)=>checked_path m y r e c b k|_=>false end end
|_=>false end.
Definition passes i p r e:=if i=?156 then checked_path LN p r e 0 0 0 else checked (local i) premium p r e 0 0 0.
Definition word_ok (t:N*(N*wordLang.prog 64)):bool:=
let p:=snd(snd t) in supported p && (bool_decide(pair premium (fst t) p = premium(Some(fst t)))) &&
passes (fst t) p C 0 && passes (fst t) p 0 C && passes (fst t) p 0 0.
Lemma word_checked:List.forallb word_ok QaTg.measured_words=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque final_table.
End QbmA.

Module Qbcn.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.

Import QaTg QbmA.
Definition lcount(n:nat):=Nat.min 22 n.
Fixpoint mark (n:nat) (p:wordLang.prog 64):wordLang.prog 64:=
match p with
|wordLang.Seq x y=>wordLang.Seq (mark n x)(mark n y)
|wordLang.If c r i x y=>wordLang.If c r i (mark n x)(mark n y)
|wordLang.Loop a x b=>wordLang.Loop a (wticks (lcount n) (mark n x)) b
|wordLang.Call (Some (v,(l,(q,lab)))) d a h=>
wordLang.Call (Some(v,(l,(mark n q,lab)))) d a
(match h with None=>None|Some(j,(t,ls))=>Some(j,(mark n t,ls)) end)
|_=>p end.
Definition rounds (i:N):nat:=if i=?156 then 550%nat else if (i <? 64) || (i =? 90) || (i =? 91) then O else 1%nat.
Lemma rounds_price i:local i=2*N.of_nat(rounds i).
Proof. unfold local,rounds;destruct(i=?156),((i <? 64) || (i =? 90) || (i =? 91));reflexivity. Qed.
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
End Qbcn.

Module QaZT.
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
Import Qcix Qciy Qciz.


Import QaHj Qbd2 QcKl QbyA QbVj.


Import QctX.
Import QbmA Qbcn.
Fixpoint inside (n:nat) (p:stackLang.prog 64):stackLang.prog 64:=
match p with
|Seq x y=>Seq(inside n x)(inside n y)
|If c r i x y=>If c r i (inside n x)(inside n y)
|Loop x=>Loop(ticks n (inside n x))
|Call (Some (x,lab)) d h=>Call (Some(inside n x,lab)) d (match h with None=>None|Some(y,k)=>Some(inside n y,k) end)
|_=>p end.
Definition deploy (t:N*stackLang.prog 64):=
let '(i,p):=t in (i,match p with
|Seq h b=>Seq h(ticks (N.to_nat(levy i)) (inside (lcount (rounds i)) b))
|_=>p end).
Definition ds:=List.map deploy QbyA.ds.
Definition raw:=QctX.compile ds.
Definition allocated:=stack_alloc.compile (backend.data_conf baselineBackendConfig) raw.
Definition measured_removed:=stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated.
Definition metered:=stack_names.compile guest_names measured_removed.
Lemma raw_eq:QctX.compile ds=raw.
Proof. reflexivity. Qed.
Lemma allocated_eq:stack_alloc.compile (backend.data_conf baselineBackendConfig) raw=allocated.
Proof. reflexivity. Qed.
Lemma removed_eq:stack_remove.compile false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location allocated=measured_removed.
Proof. reflexivity. Qed.
Lemma renamed_eq:stack_names.compile guest_names measured_removed=metered.
Proof. reflexivity. Qed.
End QaZT.

Module Qct0.
Import Qbd2 QaZT.

Lemma erased:emitted metered=emitted StackNames.renamed.
Proof. vm_cast_no_check(eq_refl (emitted StackNames.renamed)). Qed.
End Qct0.

Module QcKp.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import Qbd2 QaZT Qct0.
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
End QcKp.

Module Qb8O.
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

 
Import QbKW QbKX.

Import CompilerConfig.
Import BaselineCompiler.
Import Artifacts Metadata.
Import QbKV.
Import Configuration ReducedTypes.
Import Challenge NatE SubmissionModel SourceSemantics Observations MachineConfigCorrect MachineInterference.
Import GasLimit.
Import Submission SubmissionFacts NativeCompilerCorrectness BootstrapMemory BootstrapCopyChecked BootstrapInstalledMemory PackedWordMemory InstallationDomains GoodInitState PanInstallation.


Import QaJS QaOL Qbf2 Qb88 Qpc.
Import LabPrice QbrU QbGa Qb87 QbKU QaPC.
Local Opaque guest_target_config Sections.sections baselineSubmission nativeCode bitmaps bootstrapEndpoint installedMemory.
Import Qbw9 Qa98 QbYz QcD4 Qc8l QcKp Qbd2 QaZT Qct0.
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
End Qb8O.

Module QcKq.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe Qbd2 QaZT Qct0 QcKp Qb8O.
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
End QcKq.

Module QdNi.
Import Base.
Import alist sptree.
Import ZArith.
Import Qa2y Qa7I QbPy QblB QceE QcpE QbYy.
Import QaZT.
Open Scope Z_scope.

 
Definition guest_wdata : table_data := mk_data [
(0%N,body (Some (-35216)) (Some 2805) (Some 2824),None);
(1%N,body None None (Some 4),None);
(2%N,body None None (Some 4),None);
(4%N,body (Some 8) None (Some 11),None);
(5%N,body None (Some 9) None,None);
(6%N,body (Some 16) None None,None);
(64%N,body (Some (-35395)) (Some 2626) (Some 2645),None);
(65%N,body (Some (-35587)) (Some 2434) (Some 2453),None);
(66%N,body None (Some 0) (Some 12),None);
(67%N,body (Some 24) None None,None);
(68%N,body (Some (-14)) (Some 12) (Some 25),None);
(69%N,body (Some 5) None None,None);
(70%N,body (Some 7) None None,None);
(71%N,body (Some (-21)) (Some 7) (Some 20),None);
(72%N,body (Some 5) None None,None);
(73%N,body (Some 7) None None,None);
(74%N,body (Some (-22)) (Some 7) (Some 20),None);
(75%N,body (Some 5) None None,None);
(76%N,body (Some 7) None None,None);
(77%N,body (Some (-121)) None None,None);
(78%N,body (Some (-122)) None None,None);
(79%N,body (Some (-26)) None None,None);
(80%N,body (Some (-45)) None None,None);
(81%N,body (Some 14) None None,None);
(82%N,body (Some 30) None None,None);
(83%N,body (Some 14) None None,None);
(84%N,body (Some (-4)) None None,None);
(85%N,body (Some 6) None None,None);
(86%N,body (Some (-2)) None None,None);
(87%N,body (Some 4) None (Some 15),None);
(88%N,body (Some (-2)) None None,None);
(89%N,body (Some (-3)) None (Some 7),None);
(90%N,body (Some (-73)) (Some (-9)) (Some 7),None);
(91%N,body (Some (-35)) None (Some (-14)),None);
(92%N,body (Some (-11)) None None,None);
(93%N,body (Some (-11)) None None,None);
(94%N,body (Some (-26)) (Some 3) (Some 15),None);
(95%N,body (Some (-20)) (Some 11) (Some 25),None);
(96%N,body (Some (-21)) (Some 11) (Some 25),None);
(97%N,body (Some (-46)) None None,None);
(98%N,body (Some (-13)) (Some 14) (Some 29),None);
(99%N,body (Some (-10)) None None,None);
(100%N,body (Some 1) None None,None);
(101%N,body (Some (-7)) None None,None);
(102%N,body (Some (-48)) None None,None);
(103%N,body (Some (-10)) None None,None);
(104%N,body (Some (-18)) None (Some 7),None);
(105%N,body (Some (-2)) None None,Some (body (Some (-2)) None None));
(106%N,body (Some (-21)) None None,None);
(107%N,body (Some (-21)) None None,None);
(108%N,body (Some (-21)) None None,None);
(109%N,body (Some (-21)) None None,None);
(110%N,body (Some (-10)) None (Some 21),None);
(111%N,body (Some 5) None None,None);
(112%N,body (Some 5) None None,Some (body (Some 5) None None));
(113%N,body (Some 5) None None,Some (body (Some 5) None None));
(114%N,body (Some 5) None None,None);
(115%N,body (Some 0) None None,None);
(116%N,body (Some (-15)) None None,Some (body (Some (-15)) None None));
(117%N,body (Some (-95)) None None,Some (body (Some (-95)) None None));
(118%N,body (Some 35) None None,Some (body (Some 35) None None));
(119%N,body (Some (-9)) None None,None);
(120%N,body (Some (-3)) None (Some 7),None);
(121%N,body (Some (-3)) None (Some 7),None);
(122%N,body (Some (-77)) None None,None);
(123%N,body (Some (-45)) None None,None);
(124%N,body (Some 49) None None,None);
(125%N,body (Some 18) None None,Some (body (Some 18) None None));
(126%N,body (Some (-43)) None None,None);
(127%N,body (Some (-42)) None (Some 8),None);
(128%N,body (Some (-52)) None (Some 84),Some (body (Some (-55)) None (Some 81)));
(129%N,body (Some (-1)) (Some (-38)) (Some 95),None);
(130%N,body (Some (-9)) (Some (-44)) (Some 91),None);
(131%N,body (Some 7) (Some (-30)) (Some 105),Some (body (Some 4) (Some (-33)) (Some 102)));
(132%N,body (Some 13) None None,None);
(133%N,body (Some 46) (Some 0) (Some 135),None);
(134%N,body (Some 61) (Some 14) (Some 150),None);
(135%N,body (Some 5) (Some (-49)) (Some 112),None);
(136%N,body (Some 31) (Some (-52)) (Some 167),None);
(137%N,body (Some (-123)) None None,Some (body (Some (-123)) None None));
(138%N,body (Some (-126)) None (Some 7),None);
(139%N,body (Some (-119)) None (Some 17),None);
(140%N,body (Some (-131)) None (Some 41),None);
(141%N,body (Some (-2)) None None,None);
(142%N,body (Some (-2)) None None,None);
(143%N,body (Some (-8)) None (Some 7),None);
(144%N,body (Some (-1)) None (Some 8),None);
(145%N,body (Some (-4)) None (Some 7),None);
(146%N,body (Some (-38)) None (Some 7),Some (body (Some (-41)) None (Some (-26))));
(147%N,body (Some (-13)) None (Some 7),None);
(148%N,body (Some (-153)) None (Some 32),None);
(149%N,body (Some (-12)) (Some 20) (Some 36),None);
(150%N,body (Some 45) None None,None);
(151%N,body (Some 17) None (Some 7),None);
(152%N,body (Some (-40)) None (Some 7),None);
(153%N,body (Some (-253)) None (Some 41),None);
(154%N,body (Some (-15)) None (Some 7),None);
(155%N,body (Some 166) (Some 20) (Some 36),None);
(156%N,body (Some (-15624)) None (Some 7),None);
(157%N,body (Some (-15691)) None (Some 7),None);
(158%N,body (Some (-16066)) None (Some 24),None);
(159%N,body None (Some (-1)) None,None);
(160%N,body (Some (-98)) (Some (-27)) (Some 7),None);
(161%N,body (Some (-23)) (Some 3) (Some 7),None);
(162%N,body (Some (-39)) (Some 12) (Some 18),None);
(163%N,body (Some (-23)) (Some 3) (Some 7),None);
(164%N,body (Some (-36)) (Some (-16)) (Some 7),None);
(165%N,body (Some (-16)) (Some 5) (Some 26),None);
(166%N,body (Some (-38)) (Some 12) (Some 18),None);
(167%N,body (Some (-39)) (Some (-4)) (Some 7),None);
(168%N,body (Some (-3)) (Some (-73)) (Some 7),None);
(169%N,body (Some (-92)) (Some 5) (Some 19),None);
(170%N,body (Some (-117)) (Some 1) (Some 7),None);
(171%N,body (Some (-98)) (Some (-29)) (Some 7),None);
(172%N,body (Some (-48)) None None,None);
(173%N,body (Some (-48)) None None,None);
(174%N,body (Some (-3)) None (Some 7),None);
(175%N,body (Some (-4)) None (Some 7),None);
(176%N,body (Some (-14)) None (Some 7),None);
(177%N,body (Some (-3)) None (Some 7),None);
(178%N,body (Some (-13)) None (Some (-3)),None);
(179%N,body (Some (-35)) None (Some 7),None);
(180%N,body (Some (-16)) None (Some (-5)),None);
(181%N,body (Some (-4)) None (Some 7),None);
(182%N,body (Some (-25)) (Some 25) (Some 39),None);
(183%N,body (Some (-57)) (Some 20) (Some 34),None);
(184%N,body (Some (-48)) None None,None);
(185%N,body (Some (-45)) None None,None);
(186%N,body (Some (-45)) None (Some 15),None);
(187%N,body (Some (-46)) None (Some 15),None);
(188%N,body (Some 2) (Some 12) (Some 26),None);
(189%N,body (Some (-76)) (Some 24) (Some 39),None);
(190%N,body (Some 25) (Some 24) (Some 38),None);
(191%N,body (Some (-340)) (Some 34) (Some 47),None);
(192%N,body (Some (-63)) (Some (-7)) (Some 20),None);
(193%N,body (Some (-40)) None (Some 19),None);
(194%N,body (Some (-38)) None (Some 7),None);
(195%N,body (Some 2) None None,None);
(196%N,body (Some 2) None None,None);
(197%N,body (Some (-46)) None None,None);
(198%N,body (Some (-42)) (Some 32) (Some 45),None);
(199%N,body (Some (-480)) (Some 27) (Some 42),None);
(200%N,body (Some (-512)) (Some 22) (Some 37),None);
(201%N,body (Some 2) None None,None);
(202%N,body (Some (-47)) None (Some 13),None);
(203%N,body (Some (-116)) None (Some 21),None);
(204%N,body (Some (-42)) None (Some 17),None);
(205%N,body (Some (-23)) None (Some 26),Some (body (Some (-26)) None (Some 23)));
(206%N,body (Some (-52)) None (Some 7),None);
(207%N,body (Some (-15)) None (Some 3),None);
(208%N,body (Some (-22)) None (Some 7),None);
(209%N,body (Some (-25)) None (Some 4),None);
(210%N,body (Some (-33)) None (Some 21),None);
(211%N,body (Some (-23)) None (Some 7),None);
(212%N,body (Some (-100)) None (Some 25),None);
(213%N,body (Some (-36)) None (Some 18),None);
(214%N,body (Some (-24)) None (Some 5),None);
(215%N,body (Some 5) (Some (-78)) (Some 141),None);
(216%N,body (Some 7) (Some (-47)) (Some 114),None);
(217%N,body (Some (-22)) (Some (-80)) (Some 136),None);
(218%N,body (Some (-20)) (Some (-78)) (Some 138),None);
(219%N,body (Some (-31)) None (Some 23),None);
(220%N,body (Some 28) None None,None);
(221%N,body (Some 20) None None,None);
(222%N,body (Some (-55)) None None,None);
(223%N,body (Some (-98)) None (Some 7),None);
(224%N,body (Some (-69)) None (Some 7),None);
(225%N,body (Some (-40)) None (Some 25),None);
(226%N,body (Some (-105)) None (Some 74),None);
(227%N,body (Some (-165)) (Some (-124)) (Some 100),None);
(228%N,body (Some (-39)) None (Some 23),None);
(229%N,body (Some (-95)) None (Some 21),None);
(230%N,body (Some 6) None (Some 24),None);
(231%N,body (Some (-34)) (Some (-130)) (Some 28),None);
(232%N,body (Some (-16177)) (Some 27) (Some 42),None);
(233%N,body (Some (-15)) (Some 27) (Some 33),None);
(234%N,body (Some 2241) (Some (-1)) (Some 15),None);
(235%N,body (Some (-212)) (Some (-87)) (Some 18),None);
(236%N,body (Some (-108)) None (Some 23),None);
(237%N,body (Some (-330)) (Some 27) (Some 43),None);
(238%N,body (Some (-430)) (Some 39) (Some 56),None);
(239%N,body (Some (-640)) (Some 50) (Some 63),None);
(240%N,body (Some (-502)) (Some 33) (Some 51),None);
(241%N,body (Some (-235)) (Some 28) (Some 42),None);
(242%N,body (Some (-241)) (Some 25) (Some 41),None);
(243%N,body (Some (-530)) (Some 49) (Some 64),None);
(244%N,body (Some (-232)) None (Some 18),None);
(245%N,body None (Some (-1)) None,None);
(246%N,body (Some (-3)) None (Some 6),None);
(247%N,body (Some 8) None (Some 17),None);
(248%N,body (Some (-14)) (Some (-37)) (Some 7),None);
(249%N,body (Some (-262)) (Some 214) (Some 227),None);
(250%N,body (Some (-4)) (Some (-70)) (Some 7),None);
(251%N,body (Some (-2)) (Some (-22)) (Some 7),None);
(252%N,body (Some (-65)) (Some 11) (Some 26),None);
(253%N,body (Some 241) (Some 83) (Some 95),None);
(254%N,body (Some (-297)) (Some 1) (Some 7),None);
(255%N,body (Some (-38)) (Some (-6)) (Some 21),None);
(256%N,body (Some (-164)) (Some 312) (Some 325),Some (body (Some (-167)) (Some 309) (Some 322)));
(257%N,body (Some (-1132)) (Some 27) (Some 42),None);
(258%N,body (Some (-313)) (Some (-76)) (Some 30),None);
(259%N,body (Some (-5353)) (Some 29) (Some 44),None);
(260%N,body (Some (-1257)) (Some 30) (Some 47),None);
(261%N,body (Some (-911)) (Some 30) (Some 47),None);
(262%N,body (Some (-919)) (Some 30) (Some 47),None);
(263%N,body (Some (-1028)) (Some 30) (Some 47),None);
(264%N,body (Some (-682)) (Some 30) (Some 47),None);
(265%N,body (Some (-457)) (Some 40) (Some 48),None);
(266%N,body (Some (-2750)) (Some 47) (Some 56),None);
(267%N,body (Some (-8847)) (Some 33) (Some 49),None);
(268%N,body (Some (-92)) None (Some 19),None);
(269%N,body (Some (-81)) (Some 17) (Some 22),None);
(270%N,body (Some (-146)) (Some 30) (Some 35),None);
(271%N,body (Some (-139)) (Some 24) (Some 32),None);
(272%N,body (Some (-62)) (Some 17) (Some 22),None);
(273%N,body (Some (-37)) (Some 15) (Some 21),None);
(274%N,body (Some (-2247)) (Some 19) (Some 28),None);
(275%N,body (Some (-146)) (Some 37) (Some 46),None);
(276%N,body (Some (-431)) (Some 23) (Some 38),None);
(277%N,body (Some (-16478)) (Some 39) (Some 56),None);
(278%N,body (Some (-132)) (Some 0) (Some 15),None);
(279%N,body (Some (-56)) (Some (-12)) (Some 79),None);
(280%N,body (Some (-46)) (Some 0) (Some 93),None);
(281%N,body (Some 3) (Some (-2)) (Some 94),None);
(282%N,body (Some (-18)) (Some 26) (Some 40),None);
(283%N,body (Some (-29)) (Some 51) (Some 68),None);
(284%N,body (Some (-1)) (Some (-1)) (Some 15),None);
(285%N,body (Some (-32919)) (Some 2) (Some 84),None);
(286%N,body None (Some (-1)) None,None);
(287%N,body (Some (-32168)) (Some 20) (Some 36),None);
(288%N,body (Some (-100)) None None,None);
(289%N,body (Some (-124)) (Some 14) (Some 24),None);
(290%N,body (Some (-63)) None None,None);
(291%N,body (Some (-43)) None (Some 19),None);
(292%N,body (Some (-238)) (Some 27) (Some 41),None);
(293%N,body (Some (-109)) (Some (-8)) (Some 7),None);
(294%N,body (Some (-47)) None (Some 25),None);
(295%N,body (Some 6) (Some 24) (Some 38),None);
(296%N,body (Some 21) (Some 30) (Some 41),Some (body (Some 18) (Some 27) (Some 38)));
(297%N,body (Some 17) (Some 28) (Some 40),Some (body (Some 14) (Some 25) (Some 37)));
(298%N,body (Some (-126)) (Some 20) (Some 36),None);
(299%N,body (Some 11) None None,None);
(300%N,body (Some (-19)) (Some 36) (Some 38),None);
(301%N,body (Some (-43)) (Some 35) (Some 40),None);
(302%N,body (Some (-28)) (Some 27) (Some 23),None);
(303%N,body (Some (-23)) (Some 40) (Some 41),None);
(304%N,body (Some 1) (Some 63) (Some 64),None);
(305%N,body (Some (-20)) (Some (-37)) (Some 22),None);
(306%N,body (Some (-36)) (Some (-26)) (Some 7),Some (body (Some (-39)) (Some (-29)) (Some (-27))));
(307%N,body (Some (-131)) (Some (-121)) (Some 21),None);
(308%N,body (Some 1) (Some 26) (Some 39),Some (body (Some (-2)) (Some 23) (Some 36)));
(309%N,body (Some (-25)) (Some 0) (Some 33),None);
(310%N,body (Some (-124)) (Some 0) (Some 30),None);
(311%N,body (Some (-127)) (Some 22) (Some 52),None);
(312%N,body (Some (-78)) (Some 45) (Some 54),None);
(313%N,body (Some (-13)) (Some 18) (Some 27),None);
(314%N,body (Some (-116)) (Some 48) (Some 57),None);
(315%N,body (Some (-32)) (Some 43) (Some 33),None);
(316%N,body (Some (-65)) (Some (-54)) (Some 7),None);
(317%N,body (Some (-4)) (Some (-24)) (Some 7),None);
(318%N,body (Some (-76)) (Some (-28)) (Some 7),None);
(319%N,body (Some (-50)) (Some (-3)) (Some 30),None);
(320%N,body (Some (-177)) (Some 13) (Some 43),None);
(321%N,body (Some (-6)) (Some 23) (Some 36),None);
(322%N,body (Some (-93)) (Some (-21)) (Some 18),None);
(323%N,body (Some (-8)) None None,None);
(324%N,body (Some (-51)) (Some 23) (Some 39),None);
(325%N,body (Some (-3)) (Some (-11)) (Some 7),None);
(326%N,body (Some (-68)) None (Some (-26)),None);
(327%N,body (Some (-4)) (Some (-48)) (Some 7),None);
(328%N,body (Some (-4)) (Some (-23)) (Some 7),None);
(329%N,body (Some (-2)) (Some (-48)) (Some 7),None);
(330%N,body (Some (-4)) (Some 0) (Some 12),None);
(331%N,body (Some (-120)) (Some (-14)) (Some 9),None);
(332%N,body (Some (-144)) (Some 43) (Some 58),None);
(333%N,body (Some (-466)) (Some 45) (Some 51),None);
(334%N,body (Some (-28)) None (Some 38),None);
(335%N,body (Some (-81)) (Some 17) (Some 22),None);
(336%N,body (Some (-152)) (Some 25) (Some 32),None);
(337%N,body (Some (-142)) (Some 33) (Some 36),None);
(338%N,body (Some (-37)) (Some 15) (Some 21),None);
(339%N,body (Some (-62)) (Some 17) (Some 22),None);
(340%N,body (Some (-49)) (Some 15) (Some 21),None);
(341%N,body (Some (-37)) (Some 15) (Some 21),None);
(342%N,body (Some (-139)) (Some 14) (Some 31),None);
(343%N,body (Some (-144)) (Some 14) (Some 31),None);
(344%N,body (Some (-139)) (Some 14) (Some 31),None);
(345%N,body (Some (-1610)) (Some 0) (Some 16),None);
(346%N,body (Some (-1606)) (Some 10) (Some 26),None);
(347%N,body (Some 2) None None,None);
(348%N,body (Some 6) None None,None);
(349%N,body (Some 2) None None,None);
(350%N,body (Some 6) None None,None);
(351%N,body (Some 4) None None,None);
(352%N,body (Some 6) None None,None);
(353%N,body (Some 6) None None,None);
(354%N,body (Some (-8)) None None,None);
(355%N,body (Some 2) None None,None);
(356%N,body (Some 3) None None,None);
(357%N,body (Some (-146)) (Some 37) (Some 46),None);
(358%N,body (Some (-122)) None (Some 28),None);
(359%N,body (Some (-7)) None (Some (-27)),None);
(360%N,body (Some (-39)) None (Some 7),None);
(361%N,body (Some (-82)) None (Some 22),None);
(362%N,body (Some (-41)) None (Some 24),None);
(363%N,body (Some (-341)) None (Some 44),None);
(364%N,body (Some (-39)) None (Some 27),None);
(365%N,body (Some (-82)) (Some (-367)) (Some 42),None);
(366%N,body (Some (-55)) None (Some 21),None);
(367%N,body (Some (-675)) (Some (-33)) (Some 34),None);
(368%N,body (Some (-685)) (Some (-43)) (Some 24),None);
(369%N,body (Some (-16057)) None (Some 38),None);
(370%N,body (Some (-16716)) (Some (-11)) (Some 56),None);
(371%N,body (Some (-16725)) (Some (-20)) (Some 47),None);
(372%N,body (Some (-16725)) (Some (-20)) (Some 47),None);
(373%N,body (Some (-16725)) (Some (-20)) (Some 47),None);
(374%N,body (Some (-16725)) (Some (-20)) (Some 47),None);
(375%N,body (Some (-16725)) (Some (-20)) (Some 47),None);
(376%N,body (Some (-16725)) (Some (-20)) (Some 47),None);
(377%N,body (Some (-2)) (Some (-77)) (Some 7),None);
(378%N,body (Some (-319)) (Some (-31)) (Some 35),None);
(379%N,body (Some (-355)) (Some 31) (Some 44),None);
(380%N,body (Some (-16177)) (Some 27) (Some 42),None);
(381%N,body (Some (-16525)) (Some 36) (Some 50),None);
(382%N,body (Some (-16516)) (Some 45) (Some 57),None);
(383%N,body (Some (-46)) None None,None);
(384%N,body (Some (-99)) None (Some 21),None);
(385%N,body (Some (-276)) (Some (-100)) (Some 32),None);
(386%N,body (Some (-162)) (Some 27) (Some 41),None);
(387%N,body (Some (-148)) (Some 27) (Some 44),None);
(388%N,body (Some (-225)) (Some (-36)) (Some 28),None);
(389%N,body (Some (-48)) (Some (-59)) (Some 27),None);
(390%N,body (Some 5) None None,None);
(391%N,body (Some (-39)) (Some (-32)) (Some 7),None);
(392%N,body (Some (-222)) None (Some 21),None);
(393%N,body (Some 20) (Some 34) (Some 43),None);
(394%N,body (Some 35) (Some 51) (Some 62),None);
(395%N,body (Some (-124)) (Some 23) (Some 38),None);
(396%N,body (Some (-51)) (Some 8) (Some 37),None);
(397%N,body (Some (-16180)) (Some 26) (Some 41),None);
(398%N,body (Some (-16185)) (Some 34) (Some 51),None);
(399%N,body (Some (-16187)) (Some 42) (Some 61),None);
(400%N,body (Some (-41)) (Some (-69)) (Some 33),None);
(401%N,body (Some (-16208)) (Some 50) (Some 72),None);
(402%N,body (Some (-23)) (Some (-93)) (Some 19),None);
(403%N,body (Some (-16214)) (Some 49) (Some 71),None);
(404%N,body (Some (-100)) (Some 9) (Some 38),None);
(405%N,body (Some (-86)) (Some 16) (Some 48),None);
(406%N,body (Some (-100)) (Some 9) (Some 38),None);
(407%N,body (Some (-86)) (Some 16) (Some 48),None);
(408%N,body (Some (-21)) (Some (-379)) (Some 21),None);
(409%N,body (Some (-46)) None (Some 26),None);
(410%N,body (Some (-318)) (Some (-214)) (Some 33),None);
(411%N,body (Some (-37)) (Some (-102)) (Some 34),None);
(412%N,body (Some (-265)) None (Some 31),None);
(413%N,body (Some (-105)) (Some 17) (Some 48),None);
(414%N,body (Some (-52)) (Some (-102)) (Some 32),None);
(415%N,body (Some (-89)) (Some 25) (Some 59),None);
(416%N,body (Some (-3)) None (Some 7),None);
(417%N,body (Some (-105)) (Some 17) (Some 48),None);
(418%N,body (Some (-105)) (Some 17) (Some 48),None);
(419%N,body (Some (-213)) (Some (-21)) (Some 45),None);
(420%N,body (Some (-402)) (Some 23) (Some 54),None);
(421%N,body (Some (-40)) (Some (-154)) (Some 33),None);
(422%N,body (Some (-247)) (Some (-52)) (Some 44),None);
(423%N,body (Some (-229)) (Some (-9)) (Some 57),None);
(424%N,body (Some (-466)) (Some (-16)) (Some 44),None);
(425%N,body (Some (-51)) (Some 8) (Some 37),None);
(426%N,body (Some (-306)) (Some (-260)) (Some 35),None);
(427%N,body (Some (-965)) (Some 33) (Some 64),None);
(428%N,body (Some (-429)) (Some 28) (Some 63),None);
(429%N,body (Some (-421)) (Some 28) (Some 63),None);
(430%N,body (Some (-431)) (Some 24) (Some 59),None);
(431%N,body (Some (-16544)) (Some 26) (Some 40),None);
(432%N,body (Some (-39)) (Some (-80)) (Some 7),None);
(433%N,body (Some (-209)) (Some (-66)) (Some 24),None);
(434%N,body (Some (-12)) None None,None);
(435%N,body (Some (-5)) (Some 25) (Some 39),None);
(436%N,body (Some (-21)) (Some 20) (Some 34),None);
(437%N,body (Some (-21)) (Some 10) (Some 23),None);
(438%N,body (Some (-59)) (Some 34) (Some 51),None);
(439%N,body (Some (-44)) (Some (-43)) (Some 31),None);
(440%N,body (Some (-29)) (Some (-26)) (Some 7),None);
(441%N,body (Some (-111)) (Some (-29)) (Some 47),None);
(442%N,body (Some (-100)) (Some (-34)) (Some 42),None);
(443%N,body (Some (-46)) (Some (-24)) (Some 46),None);
(444%N,body (Some (-92)) (Some (-29)) (Some 44),None);
(445%N,body (Some (-55)) (Some (-30)) (Some 44),None);
(446%N,body (Some (-39)) (Some (-35)) (Some 41),None);
(447%N,body (Some (-42)) (Some (-44)) (Some 32),None);
(448%N,body (Some (-37)) (Some (-42)) (Some 45),None);
(449%N,body (Some (-152)) (Some (-193)) (Some 33),None);
(450%N,body (Some (-263)) (Some (-293)) (Some 35),None);
(451%N,body (Some (-38)) None (Some 7),None);
(452%N,body (Some (-38)) None (Some 34),None);
(453%N,body (Some (-41)) None (Some 33),None);
(454%N,body (Some (-79)) (Some (-235)) (Some 7),None);
(455%N,body (Some (-286)) (Some (-140)) (Some 17),None);
(456%N,body (Some (-19)) None None,None);
(457%N,body (Some (-4)) (Some 17) (Some 27),None);
(458%N,body (Some (-34)) (Some 41) (Some 56),None);
(459%N,body (Some (-1052)) (Some 57) (Some 73),None);
(460%N,body (Some (-250)) (Some (-55)) (Some 7),None);
(461%N,body (Some (-80)) (Some (-21)) (Some 7),None);
(462%N,body (Some (-6)) None None,None);
(463%N,body (Some (-9)) None None,None);
(464%N,body (Some (-5)) None (Some 7),None);
(465%N,body (Some 1) None (Some 17),None);
(466%N,body (Some 12) None (Some 28),None);
(467%N,body (Some (-31)) None (Some 18),None);
(468%N,body (Some (-8)) None None,None);
(469%N,body (Some (-19)) (Some (-7)) None,None);
(470%N,body (Some (-10)) (Some (-6)) None,None);
(471%N,body (Some 3) (Some (-44)) (Some 7),None);
(472%N,body (Some 22) None (Some 20),None);
(473%N,body (Some 7) None None,None);
(474%N,body (Some 20) None None,None);
(475%N,body (Some (-21)) (Some (-20)) None,None);
(476%N,body (Some (-21)) (Some (-13)) (Some 7),None);
(477%N,body (Some (-13)) (Some (-2)) (Some 20),None);
(478%N,body (Some (-35)) (Some (-12)) (Some 10),None);
(479%N,body (Some (-12)) None (Some 27),None);
(480%N,body (Some (-30)) None (Some 25),None);
(481%N,body (Some (-19)) None (Some 43),None);
(482%N,body (Some (-4)) (Some (-24)) (Some 7),None);
(483%N,body (Some (-39)) (Some (-27)) (Some 44),None);
(484%N,body (Some (-137)) None (Some 7),None);
(485%N,body (Some (-174)) (Some 22) (Some 37),None);
(486%N,body (Some (-6)) None None,None);
(487%N,body (Some (-128)) (Some 20) (Some 36),None);
(488%N,body (Some (-136)) (Some 15) (Some 31),None);
(489%N,body (Some (-340)) (Some 24) (Some 40),None);
(490%N,body (Some 9) None None,None);
(491%N,body (Some 6) None None,None);
(492%N,body (Some (-17)) (Some (-5)) None,None);
(493%N,body (Some (-34)) None (Some 31),None);
(494%N,body (Some (-51)) (Some 8) (Some 37),None);
(495%N,body (Some (-39)) None (Some 41),None);
(496%N,body (Some (-16)) (Some 6) (Some 37),None);
(497%N,body (Some (-66)) (Some (-13)) (Some 13),None);
(498%N,body (Some (-54)) (Some (-13)) (Some 13),None);
(499%N,body (Some (-146)) (Some (-13)) (Some 13),None);
(500%N,body (Some (-60)) (Some (-13)) (Some 60),None);
(501%N,body (Some (-5)) (Some (-2)) (Some 104),None);
(502%N,body (Some (-44)) (Some (-13)) (Some 74),None);
(503%N,body (Some 10) (Some 13) (Some 119),None);
(504%N,body (Some (-61)) (Some (-13)) (Some 66),None);
(505%N,body (Some (-35)) (Some (-13)) (Some 121),None);
(506%N,body (Some (-299)) (Some (-13)) (Some 13),None);
(507%N,body (Some (-53)) (Some (-13)) (Some 13),None);
(508%N,body (Some (-86)) (Some (-13)) (Some 13),None);
(509%N,body (Some (-86)) (Some (-13)) (Some 13),None);
(510%N,body (Some (-86)) (Some (-13)) (Some 13),None);
(511%N,body (Some (-86)) (Some (-13)) (Some 13),None);
(512%N,body (Some (-67)) (Some (-13)) (Some 13),None);
(513%N,body (Some (-98)) (Some (-13)) (Some 13),None);
(514%N,body (Some (-47)) (Some (-13)) (Some 13),None);
(515%N,body (Some (-47)) (Some (-13)) (Some 13),None);
(516%N,body (Some (-47)) (Some (-13)) (Some 13),None);
(517%N,body (Some (-32)) (Some (-13)) (Some 13),None);
(518%N,body (Some (-46)) (Some (-13)) (Some 13),None);
(519%N,body (Some (-54)) (Some (-13)) (Some 13),None);
(520%N,body (Some (-54)) (Some (-13)) (Some 13),None);
(521%N,body (Some (-60)) (Some (-13)) (Some 13),None);
(522%N,body (Some (-153)) (Some (-13)) (Some 13),None);
(523%N,body (Some (-16174)) (Some (-13)) (Some 13),None);
(524%N,body (Some 22) None (Some 21),None);
(525%N,body (Some (-44)) (Some (-13)) (Some 13),None);
(526%N,body (Some (-77)) (Some (-13)) (Some 13),None);
(527%N,body (Some (-8)) (Some 2) (Some 23),None);
(528%N,body (Some (-8)) (Some 2) (Some 23),None);
(529%N,body (Some 3) (Some 2) (Some 14),None);
(530%N,body (Some (-51)) (Some (-13)) (Some 32),None);
(531%N,body (Some (-49)) (Some (-13)) (Some 26),None);
(532%N,body (Some (-96)) (Some (-13)) (Some 44),None);
(533%N,body (Some (-8)) (Some 2) (Some 23),None);
(534%N,body (Some (-53)) (Some (-13)) (Some 18),None);
(535%N,body (Some (-21)) (Some (-13)) (Some 13),None);
(536%N,body (Some (-198)) (Some (-7)) (Some 7),None);
(537%N,body (Some (-29)) (Some 5) (Some 16),None);
(538%N,body (Some 31) None None,None);
(539%N,body (Some 14) (Some 5) (Some 16),None);
(540%N,body (Some 0) None None,None);
(541%N,body (Some (-23)) (Some (-40)) None,None);
(542%N,body (Some (-59)) (Some 2) (Some 14),None);
(543%N,body (Some (-14)) (Some 2) (Some 14),None);
(544%N,body (Some (-72)) (Some 2) (Some 14),None);
(545%N,body (Some (-9)) (Some 23) (Some 37),None);
(546%N,body (Some (-415)) (Some (-12)) (Some 14),None);
(547%N,body (Some (-259)) None (Some 31),None);
(548%N,body (Some (-276)) (Some (-217)) (Some 31),None);
(549%N,body (Some (-647)) (Some (-13)) (Some 17),None);
(550%N,body (Some (-1365)) (Some 2) (Some 13),None);
(551%N,body (Some (-305)) (Some (-13)) (Some 13),None);
(552%N,body (Some (-355)) (Some 2) (Some 13),None);
(553%N,body (Some (-47)) (Some 2) (Some 22),None);
(554%N,body (Some (-168)) (Some (-13)) (Some 41),None);
(555%N,body (Some (-46)) (Some 2) (Some 23),None);
(556%N,body (Some (-47)) (Some 2) (Some 22),None);
(557%N,body (Some (-12)) (Some 2) (Some 14),None);
(558%N,body (Some (-201)) (Some 1) (Some 13),None);
(559%N,body (Some (-7)) (Some 2) (Some 24),None);
(560%N,body (Some (-68)) (Some (-10)) (Some 16),None);
(561%N,body (Some (-55)) (Some 6) (Some 34),None);
(562%N,body (Some (-8)) (Some 2) (Some 23),None);
(563%N,body (Some (-56)) (Some 5) (Some 33),None);
(564%N,body (Some (-11)) (Some 2) (Some 15),None);
(565%N,body (Some (-100)) (Some 25) (Some 59),None);
(566%N,body (Some (-178)) (Some (-13)) (Some 41),None);
(567%N,body (Some (-229)) (Some (-13)) (Some 16),None);
(568%N,body (Some (-8)) (Some 2) (Some 23),None);
(569%N,body (Some (-107)) (Some (-13)) (Some 13),None);
(570%N,body (Some (-195)) (Some (-13)) (Some 41),None);
(571%N,body (Some (-99)) (Some 17) (Some 52),None);
(572%N,body (Some 7) None None,None);
(573%N,body (Some (-12)) (Some 2) (Some 14),None);
(574%N,body (Some (-52)) (Some (-13)) (Some 13),None);
(575%N,body (Some (-62)) (Some 2) (Some 97),None);
(576%N,body (Some (-61)) (Some (-13)) (Some 13),None);
(577%N,body (Some (-47)) (Some 2) (Some 22),None);
(578%N,body (Some (-7)) (Some 2) (Some 24),None);
(579%N,body (Some (-7)) (Some 2) (Some 24),None);
(580%N,body (Some (-7)) (Some 2) (Some 24),None);
(581%N,body (Some (-7)) (Some 2) (Some 24),None);
(582%N,body (Some (-53)) (Some 2) (Some 14),None);
(583%N,body (Some (-7)) (Some 2) (Some 24),None);
(584%N,body (Some (-16296)) (Some 120) (Some 135),None);
(585%N,body (Some (-42)) (Some (-41)) (Some 24),None);
(586%N,body (Some (-24)) (Some (-12)) (Some 14),None);
(587%N,body None (Some (-12)) (Some 14),None);
(588%N,body (Some (-1516)) (Some 3) (Some 15),None);
(589%N,body (Some (-10)) None (Some 15),None);
(590%N,body (Some (-33)) (Some (-138)) (Some 7),None);
(591%N,body (Some (-108)) (Some 34) (Some 71),None);
(592%N,body (Some (-121)) (Some 30) (Some 62),None);
(593%N,body (Some (-198)) (Some 46) (Some 62),None);
(594%N,body (Some (-108)) (Some 20) (Some 55),None);
(595%N,body (Some (-4)) (Some (-36)) (Some 7),None);
(596%N,body (Some (-448)) (Some 39) (Some 58),None);
(597%N,body (Some 38) None (Some 24),None);
(598%N,body (Some 176) (Some 464) (Some 487),None);
(599%N,body (Some 461) (Some 476) (Some 500),None);
(600%N,body (Some (-12)) (Some (-27)) (Some 14),None);
(601%N,body (Some (-52)) (Some 47) (Some 57),None);
(602%N,body (Some (-42)) (Some (-29)) (Some 7),None);
(603%N,body (Some 18) (Some 36) (Some 62),None);
(604%N,body (Some 18) None None,None);
(605%N,body (Some (-118)) (Some 51) (Some 70),None);
(606%N,body (Some (-48)) (Some 35) (Some 56),None);
(607%N,body (Some (-16704)) (Some (-15)) (Some 7),None);
(608%N,body (Some (-574)) (Some (-12)) (Some 54),None);
(609%N,body (Some 23) None None,None);
(610%N,body (Some (-38)) (Some 45) (Some 56),None);
(611%N,body (Some (-65)) None (Some 22),None);
(612%N,body (Some (-59)) (Some 65) (Some 65),None);
(613%N,body (Some 12) (Some (-4)) (Some 10),None);
(614%N,body (Some (-16206)) (Some 30) (Some 45),None);
(615%N,body (Some (-32470)) (Some 32) (Some 47),None);
(616%N,body (Some (-114)) (Some 40) (Some 71),None);
(617%N,body (Some (-16508)) (Some 3) (Some 14),None);
(618%N,body (Some (-32654)) (Some 3) (Some 14),None);
(619%N,body (Some 44) (Some 150) (Some 148),None);
(620%N,body (Some (-81)) None (Some 18),None);
(621%N,body (Some (-479)) (Some (-12)) (Some 14),None);
(622%N,body (Some (-376)) (Some (-12)) (Some 14),None);
(623%N,body (Some (-242)) (Some (-12)) (Some 14),None);
(624%N,body (Some (-247)) (Some (-12)) (Some 14),None);
(625%N,body (Some (-177)) (Some 23) (Some 39),None);
(626%N,body (Some 130) (Some 0) (Some 16),None);
(627%N,body (Some (-91)) None None,None);
(628%N,body (Some (-8)) None None,None);
(629%N,body (Some (-7)) None None,None);
(630%N,body (Some (-3)) None (Some 7),None);
(631%N,body (Some (-297)) None (Some 31),None);
(632%N,body (Some 120) (Some 0) (Some 16),None);
(633%N,body (Some (-26)) None None,None);
(634%N,body (Some (-313)) None (Some 27),None);
(635%N,body (Some (-98)) None None,None);
(636%N,body (Some (-48)) None None,None);
(637%N,body (Some (-96)) None None,None);
(638%N,body (Some (-39)) None (Some 7),None);
(639%N,body (Some (-88)) None (Some 21),None);
(640%N,body (Some (-42)) None (Some 7),None);
(641%N,body (Some (-240)) (Some 41) (Some 55),None);
(642%N,body (Some (-40)) None (Some 14),None);
(643%N,body (Some (-114)) None (Some 22),None);
(644%N,body (Some (-17)) None (Some 32),Some (body (Some (-20)) None (Some 29)));
(645%N,body (Some (-63)) None (Some 61),None);
(646%N,body (Some 125) None (Some 249),None);
(647%N,body (Some (-31)) None (Some 23),None);
(648%N,body (Some 28) None None,None);
(649%N,body (Some 20) None None,None);
(650%N,body (Some (-97)) None (Some 237),None);
(651%N,body (Some (-67)) None (Some 164),None);
(652%N,body (Some (-197)) None (Some 100),None);
(653%N,body (Some (-38)) None (Some 176),None);
(654%N,body (Some 53) None (Some 408),None);
(655%N,body (Some (-27)) (Some 6) (Some 236),None);
(656%N,body (Some (-9)) (Some 19) (Some 110),None);
(657%N,body (Some 703) (Some 331) (Some 346),None);
(658%N,body (Some (-22)) None (Some 27),None);
(659%N,body (Some (-107)) None (Some 22),None);
(660%N,body (Some (-41)) None (Some 18),None);
(661%N,body (Some (-38)) None (Some 11),Some (body (Some (-41)) None (Some 8)));
(662%N,body (Some (-26)) None (Some 23),None);
(663%N,body (Some (-46)) None (Some 3),None);
(664%N,body (Some (-30)) None (Some 56),None);
(665%N,body (Some (-145)) None (Some 28),None);
(666%N,body (Some (-107)) None (Some 58),None);
(667%N,body (Some (-41)) None (Some 18),None);
(668%N,body (Some (-199)) (Some 31) (Some 45),None);
(669%N,body (Some (-201)) (Some 29) (Some 44),None);
(670%N,body (Some (-24)) (Some (-3)) (Some 42),None);
(671%N,body (Some (-39)) (Some 31) (Some 48),None);
(672%N,body (Some (-39)) None (Some 24),None);
(673%N,body (Some (-39)) None (Some 19),None);
(674%N,body (Some (-40)) None (Some 7),None);
(675%N,body (Some (-39)) None (Some 17),None);
(676%N,body (Some (-54)) None None,None);
(677%N,body (Some (-34)) None None,None);
(678%N,body (Some (-113)) None (Some 17),None);
(679%N,body (Some (-83)) None (Some 18),None);
(680%N,body (Some (-259)) None (Some 33),None);
(681%N,body (Some (-63)) None None,None);
(682%N,body (Some (-906)) (Some 41) (Some 56),None);
(683%N,body (Some (-159)) (Some (-97)) (Some 23),None);
(684%N,body (Some (-626)) (Some 44) (Some 59),None);
(685%N,body (Some (-281)) (Some 58) (Some 73),None);
(686%N,body (Some (-159)) None (Some 18),None);
(687%N,body (Some (-84)) None (Some 18),None);
(688%N,body (Some (-40)) None (Some 31),None);
(689%N,body (Some (-41)) None (Some 7),None);
(690%N,body (Some (-35)) None (Some 13),None);
(691%N,body (Some (-728)) (Some 28) (Some 44),None);
(692%N,body (Some (-114)) (Some (-72)) (Some 36),None);
(693%N,body (Some (-2245)) (Some 30) (Some 46),None);
(694%N,body (Some 503) (Some 588) (Some 723),None);
(695%N,body (Some (-47)) None (Some 22),None);
(696%N,body (Some (-35)) (Some (-54)) (Some 22),None);
(697%N,body (Some (-154)) None (Some 26),None);
(698%N,body (Some (-55)) (Some 28) (Some 44),None);
(699%N,body (Some (-43)) (Some 29) (Some 44),None);
(700%N,body (Some 363) (Some 729) (Some 745),None);
(701%N,body (Some (-209)) (Some 16) (Some 32),None);
(702%N,body (Some (-196)) (Some 17) (Some 33),None);
(703%N,body (Some 184) (Some 696) (Some 715),None);
(704%N,body (Some 8828) (Some 2) (Some 17),None);
(705%N,body (Some (-4)) None None,None);
(706%N,body (Some 2) None None,Some (body (Some 2) None None));
(707%N,body (Some (-21)) None None,None);
(708%N,body (Some (-2)) None None,None);
(709%N,body (Some (-10)) None None,None);
(710%N,body (Some 4) None (Some 26),None);
(711%N,body (Some (-37)) None (Some 7),None);
(712%N,body (Some 17) None (Some 34),None);
(713%N,body (Some (-2)) None (Some 20),None);
(714%N,body (Some (-69)) None (Some 7),Some (body (Some (-72)) None (Some (-50))));
(715%N,body (Some (-75)) None (Some 1),None);
(716%N,body (Some (-45)) None (Some 31),None);
(717%N,body (Some (-75)) None (Some 1),None);
(718%N,body (Some (-11)) None None,Some (body (Some (-11)) None None));
(719%N,body (Some (-22)) None (Some 7),None);
(720%N,body (Some 22) None (Some 41),None);
(721%N,body (Some (-18)) None (Some 70),None);
(722%N,body (Some 8) None (Some 43),None);
(723%N,body (Some (-68)) None (Some 14),Some (body (Some (-71)) None (Some 11)));
(724%N,body (Some (-49)) None (Some 14),None);
(725%N,body (Some 133) None (Some 7),None);
(726%N,body (Some 15) None (Some 32),None);
(727%N,body (Some 95) None (Some 126),None);
(728%N,body (Some (-150)) None (Some 23),None);
(729%N,body (Some (-114)) None (Some 15),None);
(730%N,body (Some (-115)) None (Some 15),None);
(731%N,body (Some (-13)) None None,None);
(732%N,body (Some 14) None None,None);
(733%N,body (Some 16) None (Some 30),None);
(734%N,body (Some 20) None (Some 26),None);
(735%N,body (Some 22) None (Some 64),None);
(736%N,body (Some 99) None (Some 100),None);
(737%N,body (Some 9) None (Some 15),None);
(738%N,body (Some 65) None (Some 66),None);
(739%N,body (Some (-33)) None (Some 52),None);
(740%N,body (Some (-11)) None (Some 84),None);
(741%N,body (Some 4) None (Some 10),None);
(742%N,body (Some (-123)) None (Some 7),None);
(743%N,body (Some (-121)) None (Some 41),None);
(744%N,body (Some (-270)) (Some 30) (Some 46),None);
(745%N,body (Some (-50)) None (Some 39),None);
(746%N,body (Some (-114)) None (Some 15),None);
(747%N,body (Some (-115)) None (Some 15),None);
(748%N,body (Some (-235)) None (Some 15),None);
(749%N,body (Some 80) None (Some 91),None);
(750%N,body (Some 72) None (Some 119),None);
(751%N,body (Some 311) None (Some 317),None);
(752%N,body (Some (-68)) (Some 31) (Some 63),None);
(753%N,body (Some (-316)) (Some 29) (Some 44),None);
(754%N,body (Some (-229)) (Some 29) (Some 102),None);
(755%N,body (Some (-114)) None (Some 15),None);
(756%N,body (Some (-343)) None (Some 27),None);
(757%N,body (Some (-355)) (Some 27) (Some 43),None);
(758%N,body (Some (-69)) (Some 192) (Some 207),None);
(759%N,body (Some (-80)) (Some 181) (Some 196),None);
(760%N,body (Some 207) None (Some 218),None);
(761%N,body (Some (-389)) (Some 43) (Some 76),None);
(762%N,body (Some 286) None (Some 376),None);
(763%N,body (Some (-606)) (Some 28) (Some 44),None);
(764%N,body (Some (-392)) (Some 38) (Some 56),None);
(765%N,body (Some (-681)) (Some 552) (Some 568),None);
(766%N,body (Some 100) None None,None);
(767%N,body (Some (-9)) None None,None);
(768%N,body (Some (-114)) None (Some 15),None);
(769%N,body (Some 47) None (Some 55),None);
(770%N,body (Some (-239)) None (Some 80),None);
(771%N,body (Some 38) None (Some 39),None);
(772%N,body (Some (-161)) (Some 30) (Some 46),None);
(773%N,body (Some (-41)) None (Some 97),None);
(774%N,body (Some (-145)) None (Some 26),Some (body (Some (-148)) None (Some 23)));
(775%N,body (Some 173) None (Some 215),None);
(776%N,body (Some (-325)) (Some 29) (Some 104),None);
(777%N,body (Some (-153)) (Some 40) (Some 58),Some (body (Some (-156)) (Some 37) (Some 55)));
(778%N,body (Some (-133)) None (Some 15),None);
(779%N,body (Some 3) None None,None);
(780%N,body (Some (-114)) None (Some 15),None);
(781%N,body (Some 84) None (Some 90),None);
(782%N,body (Some (-138)) (Some 29) (Some 210),None);
(783%N,body (Some (-109)) (Some (-11)) (Some 132),None);
(784%N,body (Some (-274)) (Some 30) (Some 57),None);
(785%N,body (Some (-113)) (Some 29) (Some 44),None);
(786%N,body (Some (-4)) (Some 28) (Some 82),Some (body (Some (-7)) (Some 25) (Some 79)));
(787%N,body (Some 324) (Some 294) (Some 369),None);
(788%N,body (Some (-689)) (Some 35) (Some 51),None);
(789%N,body (Some (-254)) (Some 40) (Some 69),None);
(790%N,body (Some 474) (Some 29) (Some 535),None);
(791%N,body (Some 472) (Some 31) (Some 476),None);
(792%N,body (Some (-485)) (Some 40) (Some 56),None);
(793%N,body (Some (-396)) (Some 40) (Some 56),None);
(794%N,body (Some (-8)) (Some (-21)) (Some 39),None);
(795%N,body (Some (-309)) None (Some 30),None);
(796%N,body (Some (-483)) None (Some 67),None);
(797%N,body (Some 13) None (Some 88),None);
(798%N,body (Some 70) (Some 29) (Some 261),None);
(799%N,body (Some (-541)) (Some 43) (Some 88),None);
(800%N,body (Some (-653)) (Some 30) (Some 45),None);
(801%N,body (Some (-1195)) (Some 29) (Some 160),None);
(802%N,body (Some (-255)) (Some 31) (Some 47),None);
(803%N,body (Some (-1368)) (Some 28) (Some 44),None);
(804%N,body (Some (-2820)) (Some 34) (Some 167),None);
(805%N,body (Some 79) (Some 15) (Some 51),None);
(806%N,body (Some 57) (Some 36) (Some 54),None);
(807%N,body (Some (-52)) None (Some 21),None);
(808%N,body (Some (-2559)) (Some 30) (Some 46),None);
(809%N,body (Some 8834) (Some 11) (Some 28),None);
(810%N,body (Some 323) (Some 374) (Some 451),None);
(811%N,body (Some 136) (Some 163) (Some 184),None);
(812%N,body (Some 625) (Some 613) (Some 740),None);
(813%N,body (Some 287) (Some 314) (Some 339),None);
(814%N,body (Some (-82)) (Some 148) (Some 164),None);
(815%N,body (Some 86) (Some 117) (Some 163),None);
(816%N,body (Some 174) (Some 192) (Some 324),None);
(817%N,body (Some (-223)) (Some 28) (Some 44),None);
(818%N,body (Some 9834) (Some 8834) (Some 8849),None);
(819%N,body (Some (-8)) None None,None);
(820%N,body (Some (-8)) None None,None);
(821%N,body (Some 276) (Some 344) (Some 422),None);
(822%N,body (Some 18) (Some 62) (Some 84),None);
(823%N,body (Some 578) (Some 583) (Some 711),None);
(824%N,body (Some 169) (Some 213) (Some 239),None);
(825%N,body (Some (-170)) (Some 77) (Some 94),None);
(826%N,body (Some 40) (Some 88) (Some 135),None);
(827%N,body (Some 128) (Some 163) (Some 296),None);
(828%N,body (Some (-269)) (Some (-1)) (Some 16),None);
(829%N,body (Some (-46)) None (Some 16),None);
(830%N,body (Some 20) (Some 17) (Some 36),None);
(831%N,body (Some (-246)) (Some 23) (Some 42),None);
(832%N,body (Some (-225)) (Some 17) (Some 33),None);
(833%N,body (Some (-409)) (Some 21) (Some 37),None);
(834%N,body (Some (-418)) (Some 5) (Some 16),None);
(835%N,body (Some (-220)) None (Some 19),None);
(836%N,body (Some (-742)) (Some (-173)) (Some 31),None);
(837%N,body (Some 276) (Some 547) (Some 568),None);
(838%N,body (Some (-16099)) (Some 31) (Some 45),None);
(839%N,body (Some (-157)) (Some (-93)) (Some 19),None);
(840%N,body (Some (-129)) None (Some 19),None);
(841%N,body (Some (-45)) None None,None);
(842%N,body (Some (-164)) None (Some 7),None);
(843%N,body (Some (-530)) (Some (-18)) (Some 19),None);
(844%N,body (Some (-17)) None (Some 8),None);
(845%N,body (Some (-43)) (Some 24) (Some 108),None);
(846%N,body (Some (-49)) (Some 24) (Some 39),None);
(847%N,body (Some (-281)) (Some 38) (Some 48),None);
(848%N,body (Some (-1343)) (Some (-7)) (Some 7),None);
(849%N,body (Some (-45)) (Some (-16)) (Some 27),None);
(850%N,body (Some (-751)) (Some 42) (Some 60),None);
(851%N,body (Some 4) None (Some 21),None);
(852%N,body (Some (-231)) (Some 21) (Some 37),None);
(853%N,body (Some (-525)) (Some 42) (Some 59),None);
(854%N,body (Some (-33407)) (Some 27) (Some 43),None);
(855%N,body (Some (-8)) None None,None);
(856%N,body (Some (-8)) None None,None);
(857%N,body (Some (-5)) None (Some 25),None);
(858%N,body (Some (-42)) (Some 7) (Some 26),None);
(859%N,body (Some (-126)) (Some 21) (Some 37),None);
(860%N,body (Some (-950)) (Some 39) (Some 58),None);
(861%N,body (Some (-1251)) (Some 37) (Some 56),None);
(862%N,body (Some (-377)) (Some 12) (Some 40),None);
(863%N,body (Some (-37622)) (Some 39) (Some 57),None);
(864%N,body (Some (-12)) (Some 21) (Some 37),None);
(865%N,body (Some (-476)) (Some 37) (Some 56),None);
(866%N,body (Some (-97)) (Some 28) (Some 41),None);
(867%N,body (Some (-5142)) (Some 33) (Some 47),None);
(868%N,body (Some (-26327)) (Some 28) (Some 44),None);
(869%N,body (Some (-109910)) (Some 16) (Some 32),None);
(870%N,body (Some (-109904)) (Some 27) (Some 43),None);
(871%N,body (Some (-109898)) (Some 38) (Some 54),None);
(872%N,body (Some (-109892)) (Some 49) (Some 65),None);
(873%N,body (Some (-109886)) (Some 60) (Some 76),None);
(874%N,body (Some (-109880)) (Some 71) (Some 87),None);
(875%N,body (Some (-109874)) (Some 82) (Some 98),None);
(876%N,body (Some (-109868)) (Some 93) (Some 109),None);
(877%N,body (Some 77) (Some 106) (Some 122),None)
] None.

Theorem guest_wtable_checked : check_wtable guest_kinds (Z.of_N 14) guest_wdata QaZT.metered=true.
Proof. vm_compute; reflexivity. Qed.
 
Theorem guest_wentry_checked : wentry_ok 14 guest_wdata 0 2810=true.
Proof. vm_compute; reflexivity. Qed.
End QdNi.

Module QdNj.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.

Import QaTh.

Import Qb8W.


Import QbPy Qa98 QblB QbYy QceE QcpE Qbd2 QaZT Qct0 QdNi.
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

 
Theorem guest_weighted_entry_tight {c F} : weighted_entry_rate c F (kind_cost guest_kinds) 14 2810.
Proof. exact (guest_weighted_entry_table guest_kinds 14 guest_wdata 2810 guest_wtable_checked guest_wentry_checked). Qed.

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
End QdNj.

Module QdNk.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbyF Qbw9.

Import QbNv Qa98 QblB QbYy QbYz QcY7 Qb8O QdNj QcKq.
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

Theorem guest_native_rate : native_rate 14 2810.
Proof. exact (weighted_native_rate (kind_cost guest_kinds) 14 2810 guest_kinds_cover guest_weighted_entry_tight). Qed.

 
Definition weighted_score limit := 23077+(14*limit+2810).
Theorem weighted_run_certificate limit : renamed_run_budget limit ->
Certificate (with_budget baselineSubmission (weighted_score limit)) (finite (weighted_score limit)).
Proof. exact (certificate_at_native_rate 14 2810 limit guest_native_rate). Qed.
End QdNk.

Module QcKr.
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
Import Qcix Qciy Qciz.


Import QaHj Qbd2 QcKl QbyA QbVj.

Import QaZT.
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
End QcKr.

Module Qc8s.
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
End Qc8s.

Module QdNl.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import Qbd2 Qb8O QbyA QaTg QcKr QaZT Qc8s.

Local Opaque metered ds measured_removed allocated.

Lemma checked_allocated :
EVERY (fun '(n,p) => andb (stackProps.reg_bound p guest_frame_reg) (backend_common.stack_num_stubs <=? n+1)%N) allocated.
Proof. vm_compute;reflexivity. Qed.
End QdNl.

Module QdNm.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Local Opaque bitmaps.

Import Qbd2 Qb8O QcKq QbyA QaTg QcKr QaZT Qc8s QdNl.

Local Opaque metered ds measured_removed allocated.
Definition removed_start input ms :=
stack_namesProof.make_init guest_names (fromAList measured_removed) stack_oracle (named_start input ms).
Lemma removed_code input ms :
removed_start input ms = stackSem.set_code (fromAList measured_removed) (QbhT.removed_start input ms).
Proof.
unfold removed_start,QbhT.removed_start,named_start,QctV.named_start.
unfold Qb8O.guest_lab_start,QbU9.guest_lab_start.
generalize QcKp.measured_sections QcKm.measured_sections.
generalize (fromAList metered) (fromAList QbKK.metered)
(fromAList measured_removed) (fromAList QbrP.measured_removed).
abstract (intros;reflexivity).
Qed.
Lemma entry_present : 1 IN sptree.domain (fromAList measured_removed).
Proof.
rewrite <-QaZT.removed_eq. generalize allocated.
abstract (intros a; apply sptree.domain_lookup; eexists; rewrite sptree.lookup_fromAList;reflexivity).
Qed.
Lemma generic_discharge (s:stackSem.state 64 lab_to_target.config HostMemory) :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle QbrP.allocated s ->
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle allocated (stackSem.set_code (fromAList measured_removed) s).
Proof.
intros H. destruct H as
(_ & OR & CO & _ & SP & _ & SAVE & ST & STO & AL & LIMIT).
unfold stack_removeProof.discharge_these.
split;[exact checked_allocated|]. split;[exact OR|]. split;[exact CO|].
split;[rewrite QaZT.removed_eq;reflexivity|]. split;[exact SP|].
split.
- exact entry_present.
- exact (conj SAVE (conj ST (conj STO (conj AL LIMIT)))).
Qed.
Lemma named_discharge input ms :
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location stack_oracle allocated (removed_start input ms).
Proof.
rewrite removed_code. apply generic_discharge,QbhT.named_discharge.
Qed.
Import Qc8m.
Lemma removed_memory_setup input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
stack_removeProof.propagate_these (removed_start input ms) bitmaps 0.
Proof.
intro R. rewrite removed_code. generalize (QbhT.removed_memory_setup input ms R).
generalize (QbhT.removed_start input ms). abstract (intros s H;exact H).
Qed.

Definition allocated_start input ms :=
stack_removeProof.make_init_any guest_gen guest_heap_limit bitmaps 0 stack_oracle false (asm.addr_offset ac)
guest_frame_reg (fromAList allocated) (removed_start input ms).
Definition compiled_stack_start input ms := QaV2.guest_raw_input stack_oracle (allocated_start input ms).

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
QaV2.guest_raw_input stack_oracle (stackSem.set_code k t)=QaV2.guest_raw_input stack_oracle t.
Proof. destruct t;reflexivity. Qed.
Lemma recover (t:stackSem.state 64 lab_to_target.config HostMemory) cd cd' k :
QaV2.guest_raw_input stack_oracle (stack_removeProof.init_reduce guest_gen false (asm.addr_offset ac) guest_frame_reg cd bitmaps 0 stack_oracle (stackSem.set_code k t)) =
QaV2.guest_raw_input stack_oracle (stack_removeProof.init_reduce guest_gen false (asm.addr_offset ac) guest_frame_reg cd' bitmaps 0 stack_oracle t).
Proof.
rewrite (reduce_code t cd cd' k). apply input_code.
Qed.
Lemma restored_start input ms : target_state_rel riscvTarget bootstrapEndpoint ms ->
compiled_stack_start input ms = QbhT.compiled_stack_start input ms.
Proof.
intros R.
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (named_discharge input ms) (removed_memory_setup input ms R))) as (v & opt & _).
destruct (stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _
(conj (QbhT.named_discharge input ms) (QbhT.removed_memory_setup input ms R))) as (w & old & _).
unfold compiled_stack_start,QbhT.compiled_stack_start,allocated_start,QbhT.allocated_start,stack_removeProof.make_init_any.
rewrite opt,old.
destruct (stackSem.evaluate (stack_remove.init_code guest_gen guest_heap_limit guest_frame_reg,QbhT.removed_start input ms)) as [[r|] t] eqn:E.
{ unfold stack_removeProof.make_init_opt in old. rewrite E in old;discriminate. }
assert (L:stackSem.loc_check (fromAList measured_removed) (1,0)).
{ left. split;[reflexivity|exact entry_present]. }
pose proof (init_transport _ _ _ _ E ltac:(vm_compute;reflexivity) L) as T.
rewrite <-removed_code in T.
rewrite (QbjZ.reduced_when_initialized _ _ _ _ _ _ _ _ _ _ _ _ T opt),
(QbjZ.reduced_when_initialized _ _ _ _ _ _ _ _ _ _ _ _ E old).
exact (recover t (fromAList allocated) (fromAList QbrP.allocated) (fromAList measured_removed)).
Qed.
End QdNm.

Module Qc8t.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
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
End Qc8t.

Module Qbpb.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qc8t.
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
End Qbpb.

Module QbrQ.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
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
End QbrQ.

Module QbKL.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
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
End QbKL.

Module Qct1.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import QbKL.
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
End Qct1.

Module QcKs.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qct1 QbKL.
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
End QcKs.

Module QdNn.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qct1 QbKL QcKs.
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
End QdNn.

Module QdNo.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qct1 QbKL QcKs QdNn.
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
End QdNo.

Module QdNp.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qc8t.
Import Qbpb.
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
End QdNp.

Module Qcii.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qct1 QbKL QcKs QdNo QdNp.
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
End Qcii.

Module QdNq.
 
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

Import QaXa Qbcn QaTg.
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
intros P Code E;rewrite <-Qb8N.tgo_self.
destruct p;try discriminate P;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;
autorewrite with tgo_db;
repeat match goal with
| H:context[match ?x with _=>_ end] |- _=>
lazymatch x with context [match _ with _=>_ end]=>fail | _=>let X:=fresh in destruct x eqn:X;cbn[PAIR_MAP OPTION_MAP I]in *;autorewrite with tgo_db end
end;try solve[injection E as <- <-;rewrite ?Qb8N.tgo_self;reflexivity].
4,5:rewrite <-marks_domain,<-Code;repeat match goal with H:classical_dec _=_ |- _=>rewrite H end;injection E as <- <-;reflexivity.
4:rewrite E;change ((r,tgo (compile s) book (compile_oracle s) t)=(r,set_code book t)).
all:try injection E as <- <-.
all:match goal with |-context [tgo _ _ _ ?y]=>assert(A:compile y=compile s)by cs_const;
assert(B:compile_oracle y=compile_oracle s)by cs_const;rewrite <-A,<-B,Qb8N.tgo_self;reflexivity end.

Qed.
End Marks.
End QdNq.

Module QcKt.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import clock.
Import QdNq.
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
End QcKt.

Module QcKu.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import QbKL.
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
pose proof(prefix _ _ _ _ _ _ _ (lcount l) T)as A.
assert(Min:N.of_nat(lcount l)<=N.of_nat l)by(unfold lcount;lia).
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx.
change(2*(d+b)+due nr ex h post h r+wordSem.clock u<=fee a premium p nr ex h post h+wordSem.clock x)in L.
cbn[mark fee];fold a v.
destruct(wordSem.cont_loop r)eqn:Cont.
- destruct(wordSem.clock u=?0)eqn:Z;[injection Run as <- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
destruct(H _ _ _ eq_refl E Cont Z _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat(lcount l)+d+e),(b+j);split.
+ exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A Cont Z U).
+ assert(Q:due nr ex h post h r=h)by(destruct r as[[| | | | | | |]|];try discriminate;reflexivity).
cbn[fee]in V;fold a v in V;change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;
unfold h,a in *;lia.
- destruct(bool_decide(r=Some(wordSem.Break 0)))eqn:D.
+ apply bool_decide_spec in D;subst r.
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity].
injection Run as <- <-;split;[exact Logic.I|];exists(N.of_nat(lcount l)+d),b;split.
* eapply QbKL.last;[exact X|exact A|exact Cont|];cbn;auto.
* pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in *;unfold a in *;lia.
+ injection Run as <- <-.
assert(Q:short(wordSem.exit_loop r) /\due nr ex co br post (wordSem.exit_loop r)=due nr ex h post h r).
{ destruct r as[[| |bn|cn| | | |]|];try discriminate;cbn [short]in Sh;try subst bn;try subst cn;try discriminate;cbn[short due];auto. }
split;[exact(proj1 Q)|];exists(N.of_nat(lcount l)+d),b;split.
* eapply QbKL.last;[exact X|exact A|exact Cont|];rewrite D;auto.
* rewrite(proj2 Q);unfold a in *;lia.
Qed.
End Credit.
End QcKu.

Module Qc8u.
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
Import QaSh.
Import QaV4.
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
End Qc8u.

Module QcKv.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qc8u.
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
all:pose proof(Qc8u.branch_simulation ac cmp reg ri (mark l p)(mark l q)(shift(d+pad)s)b b)as U;
unfold branch_grade,choice in U;rewrite A1,A2,Z in U;apply U;intro;first[exact B|discriminate].
Qed.
End Credit.
End QcKv.

Module Qc8v.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qcii QcKt QcKu QcKv.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition valid (code:num_map(N*wordLang.prog 64)):=forall i n q,lookup i code=Some(n,q) ->
supported q=true /\ pair premium i q=premium(Some i) /\ passes i q C 0=true /\ passes i q 0 C=true /\ passes i q 0 0=true.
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
End Qc8v.

Module Qc8w.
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

Import Qcih.
Import QcKo QctY QctZ.
Section Count.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Definition counter i s:=wordSem.get_var 2 s=Some(Word(n2w i)).
Lemma counter_known a i s:agrees a s ->knows a i=true ->counter i s.
Proof.
intros A K;unfold knows in K;destruct(read a 2)as[w|]eqn:R;[|discriminate].
apply N.eqb_eq in K;subst i;unfold counter;rewrite n2w_w2n;apply A;exact R.
Qed.
Lemma known_counter i s:counter i s ->agrees(at_round i)s.
Proof.
intros C j w R;unfold at_round,update,read in R;rewrite lookup_insert in R.
destruct(decide(j=2))as[->|N];[injection R as <-;exact C|rewrite lookup_LN in R;discriminate].
Qed.
Lemma cut_counter i s x (names:num_map unit):
lookup 2 names<>None ->counter i s ->wordSem.cut_state(names,LN)s=Some x ->counter i x.
Proof.
intros L H E;unfold wordSem.cut_state,wordSem.cut_env,wordSem.cut_envs,wordSem.cut_names in E.
cbn[FST SND]in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;[|discriminate]end.
injection E as <-;unfold counter,wordSem.get_var in *;change(lookup 2 (union(inter(wordSem.locals s)(@LN unit))(inter(wordSem.locals s)names))=Some(Word(n2w i))).
rewrite lookup_union,!lookup_inter,H,lookup_LN;destruct(lookup 2 names);congruence.
Qed.
Lemma counted_iteration names p i s x r u:
ready names p=true ->i<=24 ->counter i s ->
wordSem.cut_state(names,LN)s=Some x ->wordSem.evaluate(p,x)=(r,u) ->
r<>Some wordSem.Error ->r<>Some wordSem.TimeOut ->
(r=Some(wordSem.Continue 0) /\ i<24 /\ counter(i+1)u) \/ (r=Some(wordSem.Break 0) /\ i=24).
Proof.
intros R I C X E NE NT.
unfold ready in R;destruct(lookup 2 names)eqn:L;[|discriminate].
pose proof(known_counter _ _ (cut_counter i s x names ltac:(congruence) C X))as A.
rewrite List.forallb_forall in R;specialize(R (N.to_nat i) ltac:(apply List.in_seq;lia)).
rewrite N2Nat.id in R;unfold advances in R.
destruct(follow _ _)as[[[v|] m]|]eqn:T;try discriminate.
destruct(follows _ _ _ _ _ _ _ T A E NE NT)as[-> U].
destruct v as[| |[|bn]|[|cn]| | | |];try discriminate.
- right;apply N.eqb_eq in R;auto.
- left;apply Bool.andb_true_iff in R as[B H];apply N.ltb_lt in B;exact(conj eq_refl (conj B (counter_known _ _ _ U H))).
Qed.
End Count.
End Qc8w.

Module QdNr.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import QbKL.
Import QctZ Qc8w.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).

Lemma cut_code names s x : wordSem.cut_state names s=Some x -> wordSem.code x=wordSem.code s.
Proof. unfold wordSem.cut_state; destruct (wordSem.cut_env _ _); [|discriminate]; intros E; injection E as <-; reflexivity. Qed.
Definition bounded ac l names p en s nr ex co br post credit:Prop:=
forall r u,wordSem.evaluate(wordLang.Loop names p en,s)=(r,u) -> good r -> short r /\
exists d b,track ac (wordLang.Loop names (wticks 22 (mark l p)) en) s r u d b /\
2*(d+b)+due nr ex co br post r+wordSem.clock u<=credit+wordSem.clock s.
Lemma rounds_bound ac l names p en s nr ex co br post:
let a:=2*N.of_nat l in let v:=fee a premium p nr ex 0 post 0 in
ready names p=true ->fee a premium p nr ex v post v<=v ->
(forall x,wordSem.clock x<=wordSem.clock s ->wordSem.code x=wordSem.code s ->paid ac l p x nr ex v post v) ->
(forall x r u,wordSem.evaluate(p,x)=(r,u) ->wordSem.code x=wordSem.code s ->wordSem.code u=wordSem.code s) ->
counter 0 s ->bounded ac l names p en s nr ex co br post (1100+v).
Proof.
intros a v Ready Price Body Stable C.
assert(H:forall n i st,(N.of_nat n+i=24) ->wordSem.clock st<=wordSem.clock s ->wordSem.code st=wordSem.code s ->
counter i st ->bounded ac l names p en st nr ex co br post (44*(25-i)+v)).
{ induction n as[|n IH];intros i st N L K I z y Run G;rewrite wev_loop in Run.
all:destruct(wordSem.cut_state(names,LN)st)as[x|]eqn:X;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity];
destruct(wordSem.evaluate(p,x))as[r u]eqn:E;
assert(G1:good r)by(split;intro Bad;rewrite Bad in Run;injection Run as <- _;destruct G;contradiction);
pose proof(proj1(wcut_state_fields _ _ _ X))as Cx;
assert(Kx:wordSem.code x=wordSem.code s)by(rewrite <-K;eapply cut_code;exact X);
destruct(Body x ltac:(lia) Kx _ _ E G1)as[Sh[d[b[T Cost]]]];
pose proof(prefix _ _ _ _ _ _ _ 22%nat T)as A;
change(2*(d+b)+due nr ex v post v r+wordSem.clock u<=fee a premium p nr ex v post v+wordSem.clock x)in Cost;
destruct(counted_iteration names p i st x r u Ready ltac:(lia) I X E (proj1 G1)(proj2 G1))as[(-> & Less & Next)|(-> & Last)];try lia.
all:try solve[
cbn[wordSem.cont_loop]in Run;rewrite bool_decide_eq_true_2 in Run by reflexivity;
destruct(wordSem.cut_state(en,LN)u)as[w|]eqn:W;[|injection Run as <- _;exfalso;apply(proj1 G);reflexivity];
injection Run as <- <-;split;[exact Logic.I|];exists(N.of_nat 22+d),b;split;
[eapply QbKL.last;[exact X|exact A|reflexivity|];cbn;auto|
pose proof(proj1(wcut_state_fields _ _ _ W));cbn[due]in *;lia]].
cbn[wordSem.cont_loop]in Run.
destruct(wordSem.clock u=?0)eqn:Z;[injection Run as <- _;exfalso;apply(proj2 G);reflexivity|].
apply N.eqb_neq in Z.
pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E)).
destruct(IH (i+1) (wordSem.dec_clock u) ltac:(lia) ltac:(change(wordSem.clock u-1<=wordSem.clock s);lia)
(Stable _ _ _ E Kx) Next _ _ Run G)as[S[e[j[U V]]]].
split;[exact S|];exists(N.of_nat 22+d+e),(b+j);split.
- exact(another _ _ _ _ _ _ _ _ _ _ _ _ _ _ X A eq_refl Z U).
- change(wordSem.clock(wordSem.dec_clock u))with(wordSem.clock u-1)in V;cbn[due]in Cost;lia. }
exact(H 24%nat 0 s eq_refl (N.le_refl _) eq_refl C).
Qed.
End Credit.
End QdNr.

Module QdNs.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qc8v Qcii QcKt QcKu QcKv.
Import Qcih QctY QctZ Qc8w QdNr.
Local Opaque final_table.
Section Credit.
Context {c F:Type}.
Implicit Types (s x u y:wordSem.state 64 (N*c) F) (p q:wordLang.prog 64).


Lemma loop_view_some p names q en:loop_view p=Some(names,q,en)->p=wordLang.Loop names q en.
Proof. destruct p;try discriminate;intros[= -> -> ->];reflexivity. Qed.
Variable ac:asm.asm_config 64.
Variable cap:N.
Hypothesis ordinary:forall p l s nr ex co br post,
wordSem.clock s<=cap -> wordSem.code s=fromAList measured_words ->supported p=true ->checked (2*N.of_nat l) premium p nr ex co br post=true ->paid ac l p s nr ex co br post.
Lemma path_paid p:forall a s r e c0 b k,
wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
agrees a s ->checked_path a p r e c0 b k=true ->paid ac 550 p s r e c0 b k.
Proof.
revert p;fix IH 1;intros p fa st r e c0 b k L K S A P;destruct p;try discriminate P.
cbn[checked_path]in P;cbn[supported]in S;apply Bool.andb_true_iff in S as[X Y].
assert(T:valid(wordSem.code st))by(rewrite K;exact rows).
destruct(loop_view p1)as[[[names q] en]|]eqn:V.
- apply loop_view_some in V;subst p1;cbn[supported]in X.
repeat rewrite Bool.andb_true_iff in P;destruct P as[[[[Z R] H] Q] D];apply N.leb_le in H.
apply seq_paid.
+ eapply (rounds_bound ac 550 names q en st r e c0 b (fee 1100 premium p2 r e c0 b k));[exact R|exact H| | |eapply counter_known;eassumption].
* intros x U W;apply ordinary;[lia|congruence|exact X|exact Q].
* intros x z u E W;rewrite(stable _ _ _ _ ltac:(rewrite W;exact T) X E);exact W.
+ intros u E;apply ordinary;[pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E));lia| |exact Y|exact D].
rewrite(stable (wordLang.Loop names q en) _ _ _ T X E);exact K.
- apply Bool.andb_true_iff in P as[Q D].
destruct(follow fa p1)as[[[z|] m]|]eqn:F1;try discriminate.
apply seq_paid;[apply ordinary;[exact L|exact K|exact X|exact Q]|].
intros u E;apply (IH p2 m);[pose proof(proj1(wordSem.evaluate_clock _ _ _ _ E));lia|now rewrite(stable _ _ _ _ T X E)|exact Y| |exact D].
exact(proj2(follows _ _ _ _ _ _ _ F1 A E ltac:(discriminate) ltac:(discriminate))).
Qed.
Lemma from_passes i p s r e:wordSem.clock s<=cap ->wordSem.code s=fromAList measured_words ->supported p=true ->
passes i p r e=true ->paid ac (rounds i) p s r e 0 0 0.
Proof.
intros L K S;unfold passes;destruct(i=?156)eqn:B.
- unfold rounds;rewrite B;apply path_paid;try assumption.
intros j w;unfold read;rewrite lookup_LN;discriminate.
- rewrite rounds_price;apply ordinary;assumption.
Qed.
End Credit.
End QdNs.

Module QdNt.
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
Import QaXa QaV5 QaV4 QaV3 QaYz QaZV QaSh.
Import Galette.cakeml.compiler.backend.proofs.word_to_stackProof.comp_correct.

Import Qa2x.
Import code.
Import Qbpb QaTg QbmA Qbcn.
Import QbrQ.
Import Qc8v Qcii QcKt QcKu QcKv.
Import QdNs.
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
injection Le as <-.
eapply charged_child;[exact Price| | | |exact Run|exact Good];
apply(from_passes ac (wordSem.clock x) (lower (wordSem.clock x) ltac:(lia)));try lia;try assumption;now rewrite E.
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
End QdNt.

Module Qc8x.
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
Import Qbpb QaTg QbmA QbrQ QdNt.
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
split; [intros z Hz; cbn in Hz; cbv [pred_set.IN pred_set.UNION pred_set.EMPTY] in Hz; tauto|]. cbn [Qbcn.mark wordLang.max_var MAX_LIST]. rewrite ?MAX_max. lia. }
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
End Qc8x.

Module QdNu.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.
 
Import QbmB Qb8L Qb8M.
Import Qbd2 QbyA QbrP QaTg.
Import Qbcn QaZT Qc8x.
Lemma metered_entries : allocation_entries QaZT.raw=true.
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
assert (good : QbrQ.good r) by (split;[exact ok|intros ->;exact answer]).
destruct (safe _ _ _ run) as (mx & depth & fits).
destruct (Qc8x.priced_entry ac first_name (wordSem.set_clock k allocated) regs r u (stackSem.set_clock k t) lens
eq_refl ltac:(vm_compute;discriminate) (conj run (conj good (fun d:N=>comp_semantics.state_rel_with_clock _ _ _ _ _ _ (k+d) related))))
as (extra & v & z & cost & exec & nz1 & nz2 & post).
change (2*extra<=k+8192) in cost. change (stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock (k+extra) t)=(z,v)) in exec.
destruct (decide (OPTION_MAP gc.compile_result r=z)) as [<-|bad].
- rewrite bool_decide_eq_true_2 in post by reflexivity. exists (k+extra),r,v. split; [lia|]. split; [exact exec|].
split; [exact answer|now rewrite <- (proj1 post)].
- rewrite bool_decide_eq_false_2 in post by exact bad.
destruct post as (_ & _ & over). rewrite depth in over; cbn in over; lia.
Qed.
End QdNu.

Module QcKw.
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
Import Qb1r.
Import QctX.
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
End QcKw.

Module QdNv.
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

Import QaA0.

Import QaCg.
Import QaLN QaGO Qhv QG Qak.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import QbjW QaIr.



Import FrontendWords.
Import QaTh QbhU.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qa3H Qbpc.



Import QbrS QbrT.

Import stackSem.
Import Qbu9 Qbva Qbpd ExactAllocation.

Import QbyC QaHj QbyD AllocationInit QbyE.



Import QaNU QbCq.



Import Qbct.
 
Import QbmB Qb8L Qb8M.
Import Qbd2 QbyA QbrP QaTg.
Import Qbcn.
Import QdNu QcKr QaZT.


Definition boosted_input {c F} co (s:stackSem.state 64 c F) :=
stack_allocProof.make_init guest_data_conf (fromAList ds) co s.
Definition approved:=List.forallb (fun t=>Qb1r.checked_func (stack_rawcall.collect_info ds LN) (fst t) (snd t)) ds.
Lemma approved_ok:approved=true.
Proof. vm_compute;reflexivity. Qed.
Lemma no_alloc:List.forallb(fun f=>fixed_program(snd f)) QaZT.raw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma allocation_guest_table {c F} (s : stackSem.state 64 c F) :
stackSem.code s=fromAList QaZT.raw ->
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
r<>Some stackSem.Error -> QcKw.finished r ->
exists fuel v, fuel<=k /\ stackSem.evaluate (stackLang.Call None (inl first_name) None,
stackSem.set_clock fuel (stackSem.set_code (fromAList QaZT.raw) t))=(r,v) /\ stackSem.ffi v=stackSem.ffi u.
Proof.
intros code Empty E ok good. rewrite <- QaZT.raw_eq.
eapply QcKw.raw_entry; [|exact code| |exact E|exact ok|exact good].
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
stackSem.evaluate (stackLang.Call None (inl first_name) None,stackSem.set_clock fuel (stackSem.set_code (fromAList QaZT.raw) t))=(OPTION_MAP gc.compile_result wr,v) /\
word_outcome wr out /\ events=io_events (stackSem.ffi v).
Proof.
intros allocated codeT Empty rel safe cost.
destruct (stack_run_word ac regs lens w t out events n rel safe cost)
as (k & wr & u & bound & run & answer & obs).
assert (ok : OPTION_MAP gc.compile_result wr<>Some stackSem.Error).
{ clear -answer. destruct wr as [[| | | | | | |]|]; try discriminate; exact (False_rect _ answer). }
assert (good:QcKw.finished (OPTION_MAP gc.compile_result wr)).
{ clear -answer. destruct wr as [[| | | | | | |]|];try (split;discriminate);exact (False_rect _ answer). }
destruct (guest_half_entry t k _ u codeT Empty run ok good) as (fuel & v & Z & exec & trace).
exists fuel,wr,v. split; [lia|]. split; [exact exec|]. split; [exact answer|now rewrite trace].
Qed.

Theorem allocated_stack_run_word {c} conf rest gcfn ac regs lens (w : wordSem.state 64 (N*c) HostMemory) (t : stackSem.state 64 c HostMemory) out events n :
let allocated:=wordSem.set_code (fromAList measured_words) w in
stackSem.code t=fromAList ds ->
let raw:=stackSem.set_code (fromAList QaZT.raw) t in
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
let before := stack_removeProof.make_init_any guest_gen guest_heap_limit bm space oracle false (asm.addr_offset ac) guest_frame_reg (fromAList QaZT.allocated) removed in
let t:=boosted_input co before in
stack_removeProof.discharge_these false (asm.addr_offset ac) guest_gen guest_heap_limit guest_frame_reg bvl_to_bvi.InitGlobals_location oracle QaZT.allocated removed ->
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
set (raw:=stack_allocProof.make_init guest_data_conf (fromAList QaZT.raw) co before).
assert (CI:stack_allocProof.CI (stackSem.compile before) guest_data_conf raw).
{ apply allocation_invariant;[apply allocation_entries_sound,metered_entries|exact empty|
apply stack_removeProof.make_init_any_stack_limit|eapply initialized_bitmap_bound;[exact D|exact P]]. }
assert (restore:stack_allocProof.tr (stackSem.compile before) (gc_fun before) guest_data_conf (regs raw) raw=before).
{ apply allocation_reconstruct; [apply stack_removeProof.make_init_any_use_store|apply stack_removeProof.make_init_any_use_stack|apply stack_removeProof.make_init_any_use_alloc|
unfold guest_data_conf;rewrite QaZT.allocated_eq;apply stack_removeProof.make_init_any_code|
apply stack_removeProof.make_init_any_compile_oracle]. }
assert (raw_eq:set_code (fromAList QaZT.raw) t=raw).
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
End QdNv.

Module QdNw.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.



Import Qbd2 QaTg QbyA.
Import Qbcn QaZT.
Definition stack_result := (fst Stack.stackResult,(fst(snd Stack.stackResult),(fst(snd(snd Stack.stackResult)),ds))).
Lemma stack_result_eq:word_to_stack.compile ac false stamped=stack_result.
Proof. vm_cast_no_check(eq_refl stack_result). Qed.
Lemma optimized_conventions : EVERY (fun '(n,(m,prg)) => wordConvs.flat_exp_conventions prg &&
wordConvs.post_alloc_conventions (reg_count ac-(5+LENGTH (avoid_regs ac))) prg) stamped.
Proof. vm_compute;reflexivity. Qed.
End QdNw.

Module Qc8y.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import QbyA QaTg QbhT Qc8q.
Import Qc8n Qcig Qbcn QaZT QdNw.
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
End Qc8y.

Module Qb1s.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qbvg QUm Qbf2 Qpc Qak Qhv Qa3H Qbct.

Import Challenge NatE.
Import BaselineCertificate.

Import semanticsProps.
Import string.
Open Scope hol_string_scope.
Local Opaque stack_removeProof.make_init_any stack_allocProof.make_init stack_namesProof.make_init stack_to_labProof.make_init.
Local Opaque comp_semantics.make_init bitmaps.

Import GasLimit.
Import SourceSemantics Observations.
Import QbmB.

Import QbyF QbPz Qbw9 QbNv Qbpe.


 
Import Qb8O QcKq QdNk QdNm Qcig Qc8r QaTg Qbcn QaZT QdNv Qc8y.
Local Transparent stack_allocProof.make_init.
Lemma boost_eq {c F} co (s:stackSem.state 64 c F):
boosted_input co s=stackSem.set_code (fromAList QaZT.ds) (QaV2.guest_raw_input co s).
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
(stackSem.set_code (fromAList QaZT.ds) (compiled_stack_start input ms)) [] 0).
rewrite (restored_start input ms R). exact (Qc8y.relation input ms R).
- exact (eq_ind_r (fun a=>wordSem.word_lang_safe_for_space a bvl_to_bvi.InitGlobals_location) safe restored).
- rewrite restored. exact cost.
Qed.

Definition word_quote n:=23077+(14*((3*n+8192)/2+1)+2810).
Theorem metered_word_certificate n:word_inputs n ->
Certificate(with_budget baselineSubmission(word_quote n))(finite(word_quote n)).
Proof. intro H;exact(weighted_run_certificate _ (word_renamed_runs _ H)). Qed.
End Qb1s.

Module Qct2.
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
Import Qawt QawN QaGe QaGP QaHM QaHN QaJO.
Import QaKt.


Import QaSl QaHj.
Import CompilerConfig.
Import BaselineCompiler SourceDeclarations.

Import pan_to_targetProof.



Local Opaque Stack.stackResult RawCalls.rawCalls StackAllocation.allocated StackRemoval.removed StackNames.renamed Sections.sections.
Import SourceFacts BackendConfigFacts MachineConfigCorrect SubmissionModel.
Import Submission SubmissionFacts.
Import QaPC QaOL QaJS.
Import HostMemory.
Import Artifacts BootstrapCopyChecked.
Import lab_to_target.


Import RegisterNameFacts.
Import QaVe QaXc QaNU QaYB.
Import Artifacts BootstrapCopyChecked.
Import Configuration.
Import asmProps.

Import Qa3J.


Import Qbd6.
Import BaselineArtifactLayout Parameters.
Import BootstrapInstalledMemory NativeEntryResources.
Import QbhX.
Import PackedWordMemory BootstrapInstalledMemory.
Import QbjZ Qbd4 QaGO QaIr QaTh.


Import SourceSemantics.
Import InstallationDomains SourceMemoryInstallation BootstrapMemory.

Import Qbj0 Qcif QbrO QaTg QbU9 QbhT QctW Qcig Qc8o.
Import Qb5R Qb5S QceF QbtA.
Import QdNg QctU Qc8p Qc8r Qb1s.
Import crep_to_loopProof.
Import QbhU Qbvg Qbf2 QUm.
Import Challenge NatE.
Import BaselineCertificate.
Import crep_to_loop.
Import Qa3H.
Import SourceDeclarations Observations SubmissionModel.
Import pan_to_wordProof.
Definition metered_initial input mem k target_mem :=
let s:=guest_loop_initial input mem k target_mem in
@loopSem.mk_state 64 HostMemory (loopSem.locals s) (loopSem.globals s) (loopSem.memory s)
(loopSem.mdomain s) (loopSem.sh_mdomain s) k (fromAList charged_loops)
(loopSem.be s) (loopSem.ffi s) (loopSem.base_addr s) (loopSem.top_addr s).
Lemma meter_code:loop_to_wordProof.code_rel(fromAList charged_loops)(fromAList front_words).
Proof.
intros i args p L;split.
- rewrite <-charged_front;apply loop_to_wordProof.lookup_prog_some_lookup_compile_prog,L.
- assert(H:EVERY (fun f => ALL_DISTINCT (fst (snd f))) charged_loops) by (vm_compute;reflexivity).
rewrite lookup_fromAList in L;apply ALOOKUP_In in L. unfold is_true in H.
rewrite EVERY_Forall,Forall_forall in H. exact(H _ L).
Qed.
Lemma guest_word_state_rel {c} input mem (w : wordSem.state 64 c HostMemory) len :
let s:=metered_initial input mem (wordSem.clock w) (wordSem.memory w) in
wordSem.mdomain w=loopSem.mdomain s -> wordSem.sh_mdomain w=loopSem.sh_mdomain s ->
wordSem.be w=loopSem.be s -> wordSem.ffi w=loopSem.ffi s ->
FLOOKUP (wordSem.store w) stackLang.CurrHeap=Some (Word (loopSem.base_addr s)) ->
FLOOKUP (wordSem.store w) stackLang.HeapLength=Some (Word len) ->
loopSem.top_addr s=(loopSem.base_addr s+n2w 2*len)%w ->
wordSem.code w=fromAList front_words -> loop_to_wordProof.state_rel s w.
Proof.
intros s md sh endian ff base size top code. exists len.
split; [reflexivity|]. split; [exact md|]. split; [exact sh|]. split; [reflexivity|].
split; [exact endian|]. split; [exact ff|]. rewrite !ALOOKUP_fmap_to_alist.
split; [exact base|]. split; [exact size|]. split; [exact top|].
split; [intros key value bad; discriminate|]. rewrite code.
exact meter_code.
Qed.
Definition unoptimized_word_start input ms := wordSem.set_code (fromAList front_words) (compiled_word_start input ms).
Lemma initial_fields {c F} co (s:stackSem.state 64 c F) :
let t:=QaV2.guest_raw_input co s in
stackSem.mdomain t=stackSem.mdomain s /\ stackSem.sh_mdomain t=stackSem.sh_mdomain s /\
stackSem.memory t=stackSem.memory s /\ stackSem.store t=stackSem.store s.
Proof. repeat split;reflexivity. Qed.
Lemma installed_memory_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
crep_to_loopProof.mem_rel installed_pan_memory (wordSem.memory (unoptimized_word_start input ms))
(crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
Proof.
destruct (installed_heap input ms R) as (_ & _ & _ & M).
intros a H;rewrite <- installed_crep_domain in H.
change (packedWordMemory installedMemory a=stackSem.memory (QaV2.guest_raw_input stack_oracle (allocated_start input ms)) a).
rewrite (proj1 (proj2 (proj2 (initial_fields stack_oracle (allocated_start input ms))))),M by exact H.
reflexivity.
Qed.
Lemma installed_loop_relation input ms (R:target_state_rel riscvTarget bootstrapEndpoint ms) :
let w:=unoptimized_word_start input ms in loop_to_wordProof.state_rel
(metered_initial input installed_pan_memory (wordSem.clock w) (wordSem.memory w)) w.
Proof.
intros w;apply (guest_word_state_rel _ _ _ (n2w 1944059904*bytes_in_word)%w).
all: pose proof (initial_fields stack_oracle (allocated_start input ms)) as (Md & Sd & Sm & St).
- change (stackSem.mdomain (QaV2.guest_raw_input stack_oracle (allocated_start input ms))=crepSem.memaddrs (guest_crep_initial input installed_pan_memory)).
rewrite Md,(proj1 (proj2 (installed_heap input ms R)));apply installed_crep_domain.
- change (stackSem.sh_mdomain (QaV2.guest_raw_input stack_oracle (allocated_start input ms))=sharedDomain).
rewrite Sd,(proj1 (proj2 (proj2 (installed_heap input ms R))));symmetry;exact baseline_source_shared_domain.
- change (stackSem.be (compiled_stack_start input ms)=false).
apply Bool.eq_true_iff_eq. pose proof (pan_to_targetProof.full_make_init_be (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg (addr_offset ac) bitmaps QbrO.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (stackSem.ffi (compiled_stack_start input ms)=sourceFfi input).
pose proof (stack_to_labProof.full_make_init_ffi (backend.stack_conf baselineBackendConfig) guest_data_conf guest_heap_limit guest_frame_reg
(addr_offset ac) bitmaps QbrO.ds (guest_lab_start input ms) guest_saved 0 stack_oracle) as H.
rewrite (concrete_full_init input ms R) in H;exact H.
- change (FLOOKUP (stackSem.store (QaV2.guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.CurrHeap=Some(Word(n2w sourceBase))).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_heap input ms R)).
- change (FLOOKUP (stackSem.store (QaV2.guest_raw_input stack_oracle (allocated_start input ms)) \\ stackLang.Handler) stackLang.HeapLength=Some(Word(n2w 1944059904*bytes_in_word)%w)).
rewrite St,DOMSUB_FLOOKUP_NEQ by discriminate;exact (proj1 (installed_limits input ms R)).
- change ((n2w heapEnd+bytes_in_word*n2w globalsWords)%w=(n2w sourceBase+n2w 2*(n2w 1944059904*bytes_in_word):word 64)%w);vm_compute;reflexivity.
- reflexivity.
Qed.
Import GasLimit.
Import Submission.
Import Qpc.
Definition loop_bound input mem target_mem out events cap:Prop:=forall start_clock:N,
exists fuel r u, fuel<=cap /\
loopSem.evaluate (loopLang.Call None (Some first_name) [] None,loopSem.set_clock fuel (metered_initial input mem start_clock target_mem))=(r,u) /\
loop_outcome r out /\ events=io_events (loopSem.ffi u).
Theorem word_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (metered_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
loop_bound input mem (wordSem.memory w) out events cap ->
exists k r u, k<=cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,wordSem.set_clock k w)=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros M T R ret price.
destruct (price (wordSem.clock w)) as (k & r & u & B & E & O & obs).
set (s:=metered_initial input mem (wordSem.clock w) (wordSem.memory w)) in *.
assert (ok : r<>Some loopSem.Error) by (intros ->; exact O).
assert (locals_ok : loop_to_wordProof.locals_rel (@LN N) (loopSem.locals (loopSem.set_clock k s)) (wordSem.locals (wordSem.set_clock k w))).
{ split; [split; [intros; exact Logic.I|intros x y [Hx _]; destruct Hx]|].
split; intros ? ? bad; discriminate. }
destruct (loop_to_wordProof.compile_correct (loopLang.Call None (Some first_name) [] None) (loopSem.set_clock k s)
r u (wordSem.set_clock k w) LN (Loc 1 0) (0,0)) as (v & wr & run & ff & post).
{ split. { exact E. } split. { exact ok. } split. { apply loop_to_wordProof.state_rel_with_clock,R. }
split. { exact locals_ok. } split. { exact ret. } split. { vm_compute; intuition congruence. }
split; [discriminate|intros x Hx; destruct Hx]. }
exists k,wr,v; split; [exact B|]. split; [exact run|].
split; [|now rewrite ff]. destruct r as [[vs|exc|bn|cn| |f|]|]; try contradiction; cbn [loop_outcome] in O.
- destruct post as (_ & -> & _); split; [reflexivity|exact O].
- subst wr; exact O.
Qed.

Theorem optimized_run_at_clock {c} input mem (w : wordSem.state 64 c HostMemory) out events cap :
(forall addr, ordinaryDomain addr -> sourceMemory addr=mem addr) ->
mem_rel mem (wordSem.memory w) (crepSem.memaddrs (guest_crep_initial input mem)) ->
loop_to_wordProof.state_rel (metered_initial input mem (wordSem.clock w) (wordSem.memory w)) w ->
lookup 0 (wordSem.locals w)=Some (Loc 1 0) ->
wordSem.code w=fromAList front_words -> wordSem.stack w=[] -> word_simpProof.gc_fun_const_ok (wordSem.gc_fun w) ->
loop_bound input mem (wordSem.memory w) out events cap ->
exists k r u, k<=cap /\
wordSem.evaluate (wordLang.Call None (Some first_name) [0] None,
wordSem.set_clock k (wordSem.set_code (fromAList measured_words) w))=(r,u) /\
word_outcome r out /\ events=io_events (wordSem.ffi u).
Proof.
intros mem_ok mem_rel initial ret code stack gc priced.
destruct (word_run_at_clock input mem w out events cap mem_ok mem_rel initial ret priced)
as (k & r & u & budget & run & answer & events_ok).
assert (ok : r<>Some wordSem.Error) by (intros ->; exact answer).
destruct (Qc8p.optimized_word_run _ _ _ _ w first_name k r u WordPipeline.word_pipeline_eq (proj1 measured_memory_conventions) (proj2 measured_memory_conventions) code stack gc run ok)
as (v & compiled & clk & trace & depth).
exists k,r,v; split; [exact budget|]. split; [exact compiled|]. split; [exact answer|now rewrite trace].
Qed.

Definition loop_inputs cap:=forall input, declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> forall target_mem,
mem_rel installed_pan_memory target_mem (crepSem.memaddrs (guest_crep_initial input installed_pan_memory)) ->
loop_bound input installed_pan_memory target_mem out events cap.
Theorem clock_word_inputs C : loop_inputs C -> word_inputs C.
Proof.
intros cost.
intros input gas out events src covered ms R.
specialize (cost input gas out events src covered).
set (w:=unoptimized_word_start input ms).
assert (ret:lookup 0 (wordSem.locals w)=Some (Loc 1 0)).
{ change (lookup 0 (insert 0 (@Loc 64 1 0) LN)=Some(Loc 1 0));rewrite lookup_insert; destruct (decide (0=0));congruence. }
assert (gc:word_simpProof.gc_fun_const_ok (wordSem.gc_fun w)).
{ change (@word_simpProof.gc_fun_const_ok 64 (word_gcFunctions.word_gc_fun guest_data_conf));apply data_to_word_gcProof.gc_fun_const_ok_word_gc_fun. }
assert (restored:wordSem.set_code (fromAList measured_words) w=compiled_word_start input ms) by reflexivity.
rewrite <- restored. exact (optimized_run_at_clock input installed_pan_memory w out events C installed_pan_agreement
(installed_memory_relation input ms R) (installed_loop_relation input ms R) ret eq_refl eq_refl gc (cost _ (installed_memory_relation input ms R))).
Qed.
End Qct2.

Module Qb8P.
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

Import QaA0.

Import QaCg.
Import Qbco QbaI Qbcp Qbcq Qbcr Qbcs.
Local Open Scope fmap_scope.
Import QaLN.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import QbfY.
Lemma expression_clock_witness {a F} ps price (s : crepSem.state a F) t ctxt l ck st :
line_delta ps=Some price -> rels s t ctxt l ->
evaluate (nested_seq ps,set_clock (clock t+ck) t)=(None,st) ->
crepSem.clock s=clock st -> ck=price.
Proof. exact(QaA0.expression_clock_witness ps price (charge s) t ctxt l ck st). Qed.
Section Grades.
Context {a : N} {F : Type}.

Theorem sequence_simulation (c1 c2:crepLang.prog a) (s:crepSem.state a F) m n :
simulation_within c1 s m ->
(forall u, crepSem.evaluate (c1,s)=(None,u) -> simulation_within c2 u (n u)) ->
simulation_within (crepLang.Seq c1 c2) s (sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H.
rewrite crepSem.fcl_evaluate in H.
destruct (crepSem.evaluate (c1,s)) as [r1 st] eqn:E1.
assert (ok : r1<>Some crepSem.Error) by (intros ->; injection H as <- _; exact (Hne eq_refl)).
destruct (first r1 st t ctxt l E1 ok Hr) as (ck1 & t1 & B1 & T1 & R1 & R2 & R3 & R4 & P1).
destruct r1 as [r|].
- injection H as <- <-. exists ck1,t1; split; [exact B1|]. split.
+ cbn [compile]; rewrite ev_Seq,T1. destruct r; reflexivity.
+ repeat (split; [assumption|]); exact P1.
- cbn [nc_res nc_post] in T1,P1.
destruct (next st eq_refl res s1 t1 ctxt l H Hne (conj R1 (conj R2 (conj R3 (conj R4 P1)))))
as (ck2 & t2 & B2 & T2 & S1 & S2 & S3 & S4 & P2).
exists (ck1+ck2),t2; split; [lia|]. split.
+ assert (ok1 : (None : option (result a))<>Some TimeOut) by discriminate.
pose proof (evaluate_add_clock_eq _ _ _ _ ck2 (conj T1 ok1)) as T.
rewrite set_clock_set_clock in T; cbn [clock set_clock] in T; rewrite <-N.add_assoc in T.
cbn [compile]; rewrite ev_Seq,T; exact T2.
+ repeat (split; [assumption|]); exact P2.
Qed.
End Grades.
Section Grades.
Context {a : N} {F : Type}.
 
Definition edge_price (s:crepSem.state a F) e (x y:crepLang.prog a) (yes no:N):=
match crepSem.eval s e with
| Some (panSem.Word w)=>let t:=negb(bool_decide(w=n2w 0)) in
comparison_cost e+(if t then yes else no)+
match crepSem.evaluate((if t then x else y),s) with (None,_)=>1 | _=>0 end
| _=>0 end.
Theorem branch_simulation (s : crepSem.state a F) e c1 c2 m n :
simulation_within c1 s m -> simulation_within c2 s n ->
simulation_within (crepLang.If e c1 c2) s (edge_price s e c1 c2 m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H. unfold edge_price.
destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|injection H as <- _; congruence].
set (c := if negb (bool_decide (w = n2w 0)) then c1 else c2) in H|-*. rewrite H.
pose proof Hr as before. destruct Hr as (R1 & R2 & R3 & R4 & R5).
cbn [compile].
destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [np [le [tmp nl]]] eqn:C.
destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
destruct (comp_exp_preserves_eval s e _ t ctxt (vmax ctxt + 1) l np le tmp nl
(conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn [wlab_wloc] in Hle.
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np R5 Ok S5) as Hl'.
set (st' := set_var tmp (Word w) st).
assert (Hr' : rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert (choose : simulation_within c s (if negb (bool_decide (w=n2w 0)) then m else n)).
{ unfold c; destruct (negb _); assumption. }
destruct (choose res s1 st' ctxt l H Hne Hr')
as (ck2 & t1 & B & T & Q1 & Q2 & Q3 & Q4 & P).
assert (Hbr : forall k, evaluate (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (compile ctxt l c1) (compile ctxt l c2) l]),
set_clock (clock t + (ck1 + k)) t) =
let '(r, s0) := cut_res l (evaluate (compile ctxt l c, set_clock (clock st + k) st'))
in match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end).
{ intros k. assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_nested_app _ _ _ _ (ev_add1 _ _ _ _ _ E Hnt k)). cbn [nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _ (Word w)) by (rewrite eval_set_clock; exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn; cbn [evaluate_body].
cbn [set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct (decide (tmp = tmp)) as [_|]; [|congruence]. cbv beta iota zeta.
cbn [word_cmp]. unfold c. destruct (negb _); reflexivity. }
destruct res as [r|].
- exists (ck1 + ck2), t1. split; [lia|]. split.
+ rewrite Hbr. change (clock st) with (clock st'). rewrite T.
destruct r; reflexivity.
+ repeat (split; [assumption|]). exact P.
- cbn [nc_res nc_post] in T, P.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
pose proof (ev_add1 _ _ _ _ _ T Hnt 1) as T1.
exists (ck1 + (ck2 + 1)),
(dec_clock (set_locals (inter (locals t1) l) (set_clock (clock t1 + 1) t1))).
split; [lia|]. split.
+ rewrite Hbr. change (clock st) with (clock st'). rewrite T1.
cbn [cut_res IS_SOME]. unfold cut_state. cbn [locals set_clock].
destruct (classical_dec _) as [_|Hn]; [|exfalso; apply Hn; apply P].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with false
by (symmetry; apply N.eqb_neq; cbn [clock set_clock set_locals]; lia) end.
cbv beta iota. apply ev_Skip.
+ split.
{ destruct Q1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold state_rel. loop_cbn.
repeat split; try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a : N} {F : Type}.
Theorem declaration_simulation (s : crepSem.state a F) v e prog b :
(forall w, crepSem.eval s e=Some w ->
let u:=crepSem.set_locals (crepSem.locals s |+ (v,w)) s in simulation_within prog u (b u)) ->
simulation_within (crepLang.Dec v e prog) s (declaration_price s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H. unfold declaration_price.
destruct (crepSem.eval s e) as [value|] eqn:Ee; [|injection H as <- _; congruence].
set (sv := crepSem.set_locals (crepSem.locals s |+ (v, value)) s) in H.
destruct (crepSem.evaluate (prog, sv)) as [r0 st0] eqn:Ep. injection H as <- <-.
pose proof Hr as before. destruct Hr as (R1 & R2 & R3 & R4 & R5).
cbn [compile].
destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [p [le [tmp nl]]] eqn:C.
destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
destruct (comp_exp_preserves_eval s e _ t ctxt (vmax ctxt + 1) l p le tmp nl
(conj Ee (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ p R5 Ok S5) as Hl'.
set (st1 := set_var tmp (wlab_wloc value) st).
assert (Hvt : vmax ctxt < tmp) by lia.
assert (Hr1 : rels sv st1 (dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel; assumption. }
destruct (IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)
as (ck2 & t1 & bound & T & Q1 & Q2 & Q3 & Q4 & P).
exists (ck1 + ck2), t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert (Hnt : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _ (wlab_wloc value)) by (rewrite eval_set_clock; exact Hle).
cbv beta iota. rewrite set_var_set_clock. change (clock st) with (clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].

assert (Hpost : (r0 = NONE \/ (exists n, r0 = SOME (crepSem.Break n)) \/
(exists n, r0 = SOME (crepSem.Continue n))) ->
locals_rel ctxt l (crepSem.res_var (crepSem.locals st0)
(v, FLOOKUP (crepSem.locals s) v)) (locals t1)).
{ intros Hr0.
assert (P' : locals_rel (dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))
by (destruct Hr0 as [->|[[n ->]|[n ->]]]; exact P).
apply (dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct (proj2 (proj2 (proj2 R5)) v pv Hpv) as (n0 & Hn0 & Hn0d & _).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof (lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0) as Hlk.
assert (Hn0t : n0 <> tmp) by (pose proof (proj1 (proj2 R5) _ _ Hn0); lia).
rewrite (unassigned_vars_evaluate_same (compile (dec_ctxt ctxt v tmp) (insert tmp tt l) prog)
(set_clock (clock st1 + ck2) st1) (nc_res r0) t1 n0 (wlab_wloc pv)).
- cbn [set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct (decide (n0 = tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as [->|[[n ->]|[n ->]]]; cbn [nc_res];
[left; reflexivity|right; right; eexists; reflexivity|right; left; eexists; reflexivity]. }
split.
{ cbn [set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct (decide (n0 = tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn [dec_ctxt vmax]; pose proof (proj1 (proj2 R5) _ _ Hn0); lia].
intros v' m Hf. cbn [dec_ctxt vars] in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct (decide (v = v')) as [->|Hne'].
- injection Hf as <-. exact Hn0t.
- intros Heq. apply Hne'. rewrite <- Heq in Hf.
exact (proj1 R5 v v' n0 n0 (conj Hn0 (conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in *. rewrite domain_insert.
right; exact Hn0d. }
destruct r0 as [[]|]; cbn [nc_post]; try exact Logic.I.
- congruence.
- apply Hpost; right; left; eexists; reflexivity.
- apply Hpost; right; right; eexists; reflexivity.
- apply Hpost; left; reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a : N} {F : Type}.
Variable e : crepLang.exp a.
Variable c : crepLang.prog a.
Variables budget body : crepSem.state a F -> N.
Theorem while_step s limit :
(forall w, crepSem.eval s e=Some (panSem.Word w) -> w<>n2w 0 -> crepSem.clock s<>0 ->
simulation_within c (crepSem.dec_clock s) (body (crepSem.dec_clock s))) ->
(crepSem.eval s e=Some (panSem.Word (n2w 0)) -> comparison_cost e+2<=limit) ->
(forall w r st, crepSem.eval s e=Some (panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate (c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e+body (crepSem.dec_clock s)+loop_rest r (budget st)<=limit /\
((r=None \/ r=Some (crepSem.Continue 0)) -> simulation_within (crepLang.While e c) st (budget st))) ->
simulation_within (crepLang.While e c) s limit.
Proof.
intros priced_body exit_price iteration_price.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H; cbn [crepSem.evaluate_body] in H; rewrite ?crepSem.fcl_evaluate in H.
destruct (crepSem.eval s e) as [[w]|] eqn:Ee; [|injection H as <- _; congruence].
assert (Hk : crepSem.clock s = clock t) by apply (rels_clock _ _ _ _ Hr).
assert (Hsub : domain l SUBSET domain (locals t)) by apply Hr.
destruct Hr as (R1 & R2 & R3 & R4 & R5).
cbn [compile].
destruct (compile_exp ctxt (vmax ctxt + 1) l e) as [np [le [tmp nl]]] eqn:C.
destruct (compile_exp_out_rel _ _ _ _ _ _ _ _ C) as (Ok & Le & El).
assert (Hv : vmax ctxt < vmax ctxt + 1) by lia.
destruct (negb (bool_decide (w = n2w 0))) eqn:Ew.
- destruct (crepSem.clock s =? 0) eqn:Ec.
+  
injection H as <- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN (set_locals (inter (locals t) l) t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn [cut_res IS_SOME]. unfold cut_state.
destruct (classical_dec _) as [_|Hn]; [|contradiction].
match goal with |- context [(clock ?x =? 0)] =>
replace (clock x =? 0) with true
by (symmetry; apply N.eqb_eq; cbn [clock set_locals]; lia) end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+  
apply N.eqb_neq in Ec.
set (u := dec_clock (set_locals (inter (locals t) l) t)).
assert (Hru : rels (crepSem.dec_clock s) u ctxt l).
{ split; [unfold u; pose proof R1 as R1'; srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut; exact R5. }
assert (Ee' : crepSem.eval (crepSem.dec_clock s) e = SOME (panSem.Word w))
by (rewrite crepProps.eval_dec_clock; exact Ee).
pose proof Hru as before. destruct Hru as (U1 & U2 & U3 & U4 & U5).
destruct (comp_exp_preserves_eval (crepSem.dec_clock s) e _ u ctxt (vmax ctxt + 1) l np le tmp nl
(conj Ee' (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn [wlab_wloc] in Hle.
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np U5 Ok S5) as Hl'.
set (st' := set_var tmp (Word w) st).
assert (Hr' : rels (crepSem.dec_clock s) st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct (crepSem.evaluate (c, crepSem.dec_clock s)) as [r s1'] eqn:Ecv.
assert (Hrne : r <> SOME crepSem.Error)
by (intros ->; cbn in H; injection H as <- _; congruence).
assert (nw : w<>n2w 0) by (unfold bool_decide in Ew; destruct (decide (w=n2w 0)); cbn in Ew; congruence).
destruct (iteration_price _ _ _ eq_refl nw Ec eq_refl) as [cost next].
destruct (priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')
as (ck2 & t2 & B2 & T & Q1 & Q2 & Q3 & Q4 & P).
set (q:=nc_res r) in T.
pose proof (ev_while_body np le tmp (compile ctxt l c) l u st w ck1 E Hle) as HB.
rewrite Ew in HB.
assert (Htop : forall K, evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0) l])) l, set_clock (clock t + (ck1 + K)) t) =
match (let '(r, s0) := cut_res l (evaluate (Seq (compile ctxt l c) (loopLang.Continue 0),
set_clock (clock st' + K) st')) in
match r with NONE => evaluate (Skip, s0) | _ => (r, s0) end) with
| (NONE, s) => evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0) l])) l, s)
| (SOME (Continue 0), s) => evaluate (Loop l (nested_seq (np ++ [Assign tmp le;
If NotEqual tmp (Imm (n2w 0)) (Seq (compile ctxt l c) (loopLang.Continue 0))
(loopLang.Break 0) l])) l, s)
| (SOME (Break 0), s) => cut_res l (NONE, s)
| (res, s) => (exit_loop res, s)
end).
{ intros K. rewrite ev_Loop_eq, cut_entry by (first [exact Hsub|rewrite <- Hk; exact Ec]).
cbv beta iota. change (dec_clock (set_locals (inter (locals t) l) t)) with u.
rewrite HB. reflexivity. }
assert (Hnt : forall r', q = SOME r' -> r' <> TimeOut ->
forall j, evaluate (compile ctxt l c, set_clock (clock st' + (ck2 + j)) st') =
(q, set_clock (clock t2 + j) t2))
by (intros r' -> Hr'' j; apply ev_add1; [exact T|intros Hc; injection Hc as Hc; exact (Hr'' Hc)]).
destruct r as [[ | | k | k | vs | eid | f]|]; subst q.
* congruence.
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct k as [|k].
-- injection H as <- <-.
exists (ck1 + (ck2 + 1)), (set_locals (inter (locals t2) l) t2). split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite (Hnt (Break 0) eq_refl ltac:(discriminate) 1).
cbn beta iota. cbn [cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. replace (clock st' + ck2) with (clock st' + (ck2 + 0)) by lia.
rewrite (Hnt (Break (N.pos k)) eq_refl ltac:(discriminate) 0). rewrite N.add_0_r, set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
destruct k as [|k].
-- destruct (next ltac:(auto) res s1 t2 ctxt l H Hne
(conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
as (ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists (ck1 + (ck2 + ck3)), t3. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite (Hnt (Continue 0) eq_refl ltac:(discriminate) ck3).
cbn [nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn [compile] in T3.
rewrite C in T3. exact T3. }
repeat (split; [assumption|]). exact P3.
-- injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. replace (clock st' + ck2) with (clock st' + (ck2 + 0)) by lia.
rewrite (Hnt (Continue (N.pos k)) eq_refl ltac:(discriminate) 0). rewrite N.add_0_r, set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
injection H as <- <-. exists (ck1 + ck2), t2. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*  
destruct (next ltac:(auto) res s1 t2 ctxt l H Hne (conj Q1 (conj Q2 (conj Q3 (conj Q4 P)))))
as (ck3 & t3 & B3 & T3 & W1 & W2 & W3 & W4 & P3).
exists (ck1 + (ck2 + ck3)), t3. split; [cbn [loop_rest] in cost; lia|]. split.
{ rewrite Htop, ev_Seq.
assert (Hnt0 : (NONE : option (result a)) <> SOME TimeOut) by discriminate.
rewrite (ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn [cut_res IS_SOME]. cbv beta iota zeta.
cbn [compile] in T3. rewrite C in T3. exact T3. }
repeat (split; [assumption|]). exact P3.
-  
injection H as <- <-.
set (u := set_locals (inter (locals t) l) t).
assert (Hru : rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut; exact R5. }
pose proof Hru as before. destruct Hru as (U1 & U2 & U3 & U4 & U5).
destruct (comp_exp_preserves_eval s e _ u ctxt (vmax ctxt + 1) l np le tmp nl
(conj Ee (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj C Hv))))))))
as (ck1 & st & E & Hle & S1 & S2 & S3 & S4 & S5).
assert (fee : ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact (compiled_expression_price e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn [wlab_wloc] in Hle.
rewrite El in S5. pose proof (locals_back ctxt l _ _ _ np U5 Ok S5) as Hl'.
pose proof (ev_while_body np le tmp (compile ctxt l c) l u st w ck1 E Hle) as HB.
rewrite Ew in HB.
set (st' := set_var tmp (Word w) st).
assert (Hl2 : locals_rel ctxt l (crepSem.locals s) (locals st'))
by (apply locals_rel_insert_gt_vmax; split; [exact Hl'|lia]).
assert (wz : w=n2w 0) by (unfold bool_decide in Ew; destruct (decide (w=n2w 0)); cbn in Ew; congruence).
pose proof Ee as zero_guard; rewrite wz in zero_guard; pose proof (exit_price ltac:(congruence)) as exit_bound.
exists (ck1 + 2), (set_locals (inter (locals st') l) st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace (clock t + (ck1 + 2)) with (clock t + ((ck1 + 1) + 1)) by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change (set_locals (inter (locals t) l) t) with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn [cut_res IS_SOME]. cbv beta iota.
change (set_clock (clock st + 1) (set_var tmp (Word w) st)) with (set_clock (clock st' + 1) st').
apply cut_exit. apply Hl2. }
split; [unfold st'; srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut; exact Hl2.
Qed.
Hypothesis priced_body : forall s, simulation_within c s (body s).
Hypothesis exit_price : forall s, crepSem.eval s e=Some (panSem.Word (n2w 0)) ->
comparison_cost e + 2 <= budget s.
Hypothesis iteration_price : forall s w r st, crepSem.eval s e=Some (panSem.Word w) -> w<>n2w 0 ->
crepSem.clock s<>0 -> crepSem.evaluate (c,crepSem.dec_clock s)=(r,st) ->
comparison_cost e + body (crepSem.dec_clock s) + loop_rest r (budget st) <= budget s.
End WhilePrice.
End Qb8P.
