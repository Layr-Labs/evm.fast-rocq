From Candidate Require Import ProofBatch0070 ProofBatch0059 ProofBatch0057 ProofBatch0047 ProofBatch0068 ProofBatch0063 ProofBatch0089 ProofBatch0085 ProofBatch0090 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0046 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0120 ProofBatch0034 ProofBatch0014 ProofBatch0001 ProofBatch0045 ProofBatch0081 ProofBatch0024 ProofBatch0039 ProofBatch0069 ProofBatch0012 ProofBatch0007 ProofBatch0065 ProofBatch0092 ProofBatch0013 ProofBatch0062 ProofBatch0054 ProofBatch0040 ProofBatch0011 ProofBatch0044 ProofBatch0126 ProofBatch0061 ProofBatch0128 ProofBatch0053 ProofBatch0035 ProofBatch0025 ProofBatch0060 ProofBatch0052 ProofBatch0056 ProofBatch0049 ProofBatch0003 ProofBatch0137 ProofBatch0051 ProofBatch0095 ProofBatch0102 ProofBatch0055 ProofBatch0080 ProofBatch0096 ProofBatch0077 ProofBatch0131 ProofBatch0002 ProofBatch0021 ProofBatch0038 ProofBatch0041 ProofBatch0036 ProofBatch0139 ProofBatch0134 ProofBatch0140 ProofBatch0130 ProofBatch0103 ProofBatch0032 ProofBatch0119 ProofBatch0082 ProofBatch0076 ProofBatch0075 ProofBatch0160 ProofBatch0156 ProofBatch0158 ProofBatch0072 ProofBatch0152 ProofBatch0161 ProofBatch0171 ProofBatch0127 ProofBatch0097 ProofBatch0099 ProofBatch0100 ProofBatch0121 ProofBatch0124 ProofBatch0125 ProofBatch0073 ProofBatch0143 ProofBatch0144 ProofBatch0141 ProofBatch0020 ProofBatch0043 ProofBatch0019 ProofBatch0018 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0154 ProofBatch0159 ProofBatch0026 ProofBatch0153 ProofBatch0155 ProofBatch0149 ProofBatch0129 ProofBatch0084 ProofBatch0064 ProofBatch0004 ProofBatch0008 ProofBatch0010 ProofBatch0005 ProofBatch0017 ProofBatch0042 ProofBatch0015 ProofBatch0162 ProofBatch0169 ProofBatch0167 ProofBatch0022 ProofBatch0029 ProofBatch0028 ProofBatch0037 ProofBatch0117 ProofBatch0074 ProofBatch0067 ProofBatch0118 ProofBatch0078 ProofBatch0116 ProofBatch0112 ProofBatch0133 ProofBatch0079 ProofBatch0113 ProofBatch0111 ProofBatch0091 ProofBatch0138 ProofBatch0142 ProofBatch0106 ProofBatch0088 ProofBatch0071 ProofBatch0050 ProofBatch0115 ProofBatch0114 ProofBatch0135 ProofBatch0147 ProofBatch0148 ProofBatch0151 ProofBatch0104 ProofBatch0105 ProofBatch0136 ProofBatch0101 ProofBatch0086 ProofBatch0150 ProofBatch0009 ProofBatch0083 ProofBatch0030 ProofBatch0157 ProofBatch0066 ProofBatch0058 ProofBatch0123 ProofBatch0122 ProofBatch0132 ProofBatch0168 ProofBatch0166 ProofBatch0048 ProofBatch0164 ProofBatch0033 ProofBatch0031 ProofBatch0163.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require Lia Relations ZArith List FunctionalExtensionality Bool.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QdpZ.
Import QAc Qat.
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
Import QT QU QQ QbF Qac Qai QJ QbR Qnu QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qh0 Qkx QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qnu QkM Qccb Qaj Qab Q1K Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 Qab Q0x Qe0 Q2F QXz QaM QkC.
  Import QdRu QdSH QdRw QdRv QdS0 QdS3 QdSI QcrA QdLT QhE Qh0 QcK QbR QdPY.
Import SourceSemantics.
Import QdSJ QdPZ Qcrn QcrE Q82 QdSK QdSL QdSM QdS2 QdSF QdSN Qkm Qe0 QdRz QdDo Qf1 QdOz Quu QdU1 QdpY.
Section Clear.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YhV bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yee caller.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis Pairs:YB QG.entry_call start 0.
Hypothesis World:Ya1 start ws.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Let Ends:=fun p s r t(_:reached QG.entry_call start p s) (_:evaluate(p,s)=(r,t))=>N.le_0_l(clock t).
Local Abbreviation Query:=(QdOz.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOz.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Ends).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Local Abbreviation R:=(row_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation I:=(scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation Mc:=(path_mapped _ _ _ _ M0 Root).
Import QaC QcrC SiteTracker.
Local Abbreviation Scan:=(proj1(proj2(proj2(proj2(proj2 Storage))))).
Lemma clear_both p u f args b ls rt:clear_effect f args=true ->YJ p f args ->reached Yb9 caller p u ->R u ->L u ->QJ.entry_call u f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock u)) /\ forall v t,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof.
intros Good Here At Inv Live Enter.
destruct(YjEa O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W del p u f args b ls rt Good At Inv Enter)as(Q&key&K&Addr).
unfold clear_effect in Good;apply andb_true_iff in Good as(G&_);apply bool_decide_spec in G;subst f.
pose proof(path_mapped _ _ _ _ Mc At)as M.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as A.
pose proof(reached_trans _ _ _ _ _ _ Root(Y63 YKe Yee caller p u _ args b ls rt At Here Enter))as Site.
destruct(Yl0K input ctxt s0 k true u args b ls rt D(proj1 M)Enter Site)as(-> &Shape).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u en key eq_refl(conj Q(conj K Live)))as Ini.
split.
- exact(paid_erase O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key D U Pairs Root World(conj A Site)M Addr Shape Ini).
- intros v t Run.
destruct(Yl13 O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key t v D U Pairs Root World(conj A Site)M Addr Shape Ini Run)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals u)t)eq_refl eq_refl eq_refl L0).
Qed.
Lemma item_live p u b ls rt v z:reached Yb9 caller p u ->L u ->QJ.entry_call u(strlit "htab_item")YjEM b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->L(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros At Live(vs&A&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ Mc At)as M;rewrite(proj1 M)in Look.
pose proof(YdJg(strlit "htab_item")eq_refl vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u(set_var(strlit "s")v(set_locals(locals u)z))Data Dt Bt Live).
Qed.
Definition at_row s:=R s/\ L s.
Lemma row_full_keeps p u f args b ls rt v t:clear_effect f args=true ->YJ p f args ->reached Yb9 caller p u ->at_row u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->at_row(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Live)Enter Run;split.
- exact(clear_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W del Writers p u f args b ls rt v t Good Here At Inv Enter Run).
- exact(proj2(clear_both p u f args b ls rt Good Here At Inv Live Enter)v t Run).
Qed.
Definition in_scan s:=I s/\ L s.
Lemma step_live p s t:del<>n2w 0 ->scan_step p=true ->reached Yb9 caller p s ->in_scan s ->evaluate(p,s)=(None,t) ->in_scan t.
Proof.
intros Nz Step At(Inv&Live)Run;split.
- exact(step_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan p s t Nz Step At Inv Run).
- destruct(step_shape p Step)as(sh&q& -> &Keep&_).
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Quu.YHU _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")YjEM b ls rt)as Enter.
assert(Types:shape_of v=sh/\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(item_live _ s b ls rt v z At Live Enter Call)as Lv.
assert(Final:at_row u).
{ refine(YjBr[strlit "del";strlit "s"]YD7 clear_effect Yb9 caller at_row _ _ row_full_keeps q Keep _ u Next(conj Row Lv)Tail).
- intros x y G M Be Lo(Ix&Lx);split.
+exact(row_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del x y G M Be Lo Ix).
+exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x y G M Be Lx).
- intros p0 x y Bad;discriminate Bad. }
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u(YcX s u(strlit "s"))eq_refl eq_refl eq_refl(proj2 Final)).
Qed.
Definition after_item:=match deletion_row with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition has_item:=match after_item with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition inc_i:=match after_item with Seq _(Assign Local _ e)=>e|_=>panLang.Const(n2w 0)end.
Definition erase_args:=[RField 1(Var Local(strlit "s"))]:list(exp 64).
Lemma clear_at_row s q x args b ls rt:del<>n2w 0 ->reached Yb9 caller deletion_row s ->in_scan s ->lreach deletion_row s q x ->YJ q(YDe true)args ->QJ.entry_call x(YDe true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Nz At(Inv&Live)Lex Here En.
change deletion_row with(DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")YjEM after_item)in At,Lex.
destruct(Yfy _ _ _ _ _ _ _ _ Lex)as[(-> &_)|(body&ls0&rt0&val&z&Enter&Run&Sh&Ty&Rest)].
{ destruct Here as(Bad&_);discriminate Bad. }
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ body ls0 rt0 val z Nz At Inv Enter Run)as Row.
pose proof(item_live _ s body ls0 rt0 val z At Live Enter Run)as Lv.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Run Sh Ty))as Nx.
change after_item with(Seq(If has_item(panLang.Call(Some(None,None))(YDe true)erase_args)panLang.Skip)(Assign Local(strlit "i")inc_i))in Nx,Rest.
destruct(QdDo.lreach_seq _ _ _ _ _ _ _ Rest Here)as[If0|(y&_&Ass)].
2:{ pose proof(YJf(Assign Local(strlit "i")inc_i)y q x(fun r w H=>ltac:(inversion H))Ass)as E;subst q;contradiction. }
destruct(YdNE _ _ _ _ _ _ If0)as[(-> &_)|(g&G&Arm)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ Nx(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ G))as Ab.
destruct(negb(bool_decide(g=n2w 0)))eqn:Test.
2:{ pose proof(YJf panLang.Skip _ q x(fun r w H=>ltac:(inversion H))Arm)as E;subst q;contradiction. }
destruct(YGb _ _ _ _ _ _ Arm)as(-> & ->).
destruct Here as(_& <-).
exact(proj1(clear_both(panLang.Call(Some(None,None))(YDe true)erase_args)_(YDe true)erase_args b ls rt eq_refl(conj eq_refl eq_refl)Ab Row Lv En)).
Qed.
Theorem scan_price(Older:forall b len,W b len ->w2n b+len<=w2n tx) (Live:L caller)q x args b ls rt:lreach Yee caller q x ->YJ q(YDe true)args ->QJ.entry_call x(YDe true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Lex Here En.
destruct(Yl15 caller x q args Lex Here)as(u&At&Visit).
destruct(Yksm caller u Mc At)as(w&v&Path&Read&_& -> &g&Guard&On).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Aw;pose proof(path_mapped _ _ _ _ Mc Aw)as Mw.
destruct(Ykso O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Storage P Ends w Aw)as(C&Out).
pose proof Storage as(_&_&_&_& (Oc&Od&Sd&Rows) &_).
pose proof(proj2(proj2(proj1 C)))as Sy.
assert(V:v=ValWord del).
{ refine(loaded_word w _ v(out+n2w 24)%w del Read _ _).
- unfold Ya in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst v.
assert(Dl:Ya(set_var(strlit "del")(ValWord del)w)(strlit "del")del)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Nz:del<>n2w 0).
{ intro E;apply On;unfold scan_guard in Guard;cbn[eval]in Guard;unfold Ya in Dl;rewrite Dl,E in Guard.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Guard;injection Guard as<-;reflexivity. }
set(c:=set_var(strlit "del")(ValWord del)w)in*.
assert(Ic:in_scan c).
{ split.
- split;[split;[exact(YjDI O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))|exact(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0))]|exact Dl].
- refine(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High w c eq_refl eq_refl eq_refl _).
exact(Yl0z O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller D U Pairs Root World be0 rcs skey fee j(proj1(proj2(proj2 Storage))) (YjGR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage) (fun a len H=>Older a len(or_introl H))(proj1 Storage)raw rd stb sd rn rc sn sc out del w Storage Older P Live Aw). }
rewrite scan_shape in Aw.
pose proof(reached_child _ _ _ _ _ _ Aw(dec_run(strlit "del")One YjEL(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Ac.
pose proof(reached_child _ _ _ _ _ _ Ac(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ Guard))as Ab.
destruct(bool_decide(g=n2w 0))eqn:G;[apply bool_decide_spec in G;contradiction|].
change(reached Yb9 caller scan_body c)in Ab.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->in_scan s ->in_scan t).
{ intros s t H M Be Lo(Is&Ls);split.
- exact(scan_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del s t H M Be Lo Is).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t H M Be Ls). }
destruct(Yl12 caller in_scan Same(fun s t=>step_live deletion_row s t Nz eq_refl)c q x args Ab Ic Visit Here)as(z&Az&Iz&Row).
exact(clear_at_row z q x args b ls rt Nz Az Iz Row Here En).
Qed.
End Clear.
End QdpZ.
Module Qdpa.
Import QcVb Qra QCp.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU Qan Qah QQ QbF Qac Qai QJ QbR Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3 Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab Qaf QJ QY Qby Qak QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR Qkx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QcrA Qcqq QdRy QdS0 QdS3 QdS2 Q39 SiteTracker Qcrn Qcr8 Qcr2 QdSF QdRz Q7S.
Import lemmas.
Import Qaq Qcr6 QcB Qan QSC Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yee caller.
Hypothesis Work:Ya1 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjDV O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb9 caller q x ->lreach Yee caller q x ->CreditInv x ->YJ q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyf start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(QcrA.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(Ybz _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex))Here En)as At.
pose proof(YN _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex)))as C.
destruct(Yl0K input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKy O item bs arr tx msg(YyY bo rcs j).
Hypothesis Scratch:Yb5 caller YcZ YcY YG.
Lemma credit_first(x y:S):reached Yb9 caller sender_credit x ->lreach Yee caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QSC.sender_operand;YiqF "gra"]).
destruct(YjCf(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YJ sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjDc O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yaa _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjBL O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl0P create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl0N input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yee caller q x ->YJ q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YVi ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjDY O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YN _ _(proj1 mapped0)_ _ Rc) (conj(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QcJ Qhv Qai QdJE QdQv QdQu QdQx Q7s Q3l QdQr Qaf QdR2 QBZ Qab QKV QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QdRF.
Import words.
Import QdRH QdRJ QdRK QdRr QdRe.
Import finite_map.
Import Q7S QdP0 QdPE Qa5 QU QdS4 Qd9O Qd8A Qab.
Import words.
Import QdSE QdSO QdSI.
Import QdU1 QdpZ QdRz QdSD QdSF QdS6 QEy IRBackCapBuilderShift.
Definition ready_work clear:=covered_starts(fun _ _ s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yee caller ->Yl0o(set_clock k s0)caller ->forall q x args b ls rt,lreach Yee caller q x ->YJ q(YDe clear)args ->QJ.entry_call x(YDe clear)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))).
Theorem clear_ready_work:ready_work true.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts)caller Rc(out&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&outer&src&Addr& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out0&del&Work&Layout&Storage&Q&_&Older) &Top&Own&Live)q x args b ls rt Lex Here En.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
pose proof(proj2(proj1 Layout))as High.
exact(scan_price O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out0 del input ctxt s0 k caller D M B Rc U P Work Layout Storage Q(w2n out+96)outer src ltac:(lia)ltac:(lia)Older Live q x args b ls rt Lex Here En).
Qed.
Theorem live_writer:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)Yae en ->forall q e args b ls rt,lreach Yae en q e ->YJ q(YDe true)args ->QJ.entry_call e(YDe true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(Ya8 _ _ _(Yab _ _ Yl0W(Yi9 13 _ clear_ready_work))).
intros input ctxt s0 k(Joint&W)en R q e args b ls rt L H E.
destruct(Yl0J true en e q args L H)as(site&body&ps&sh&val&u&Path&Call&Run&Sh&Shape&Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)Yee caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W(Ycw 13 caller)(Yg3 13 _ _ _ _ Rc)(Yl0p _ _(Joint caller Rc))q(raised 13 e)args b ls rt(YjTb 13 _ _ _ _ Tail)H(Ykih 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs&_&_&Tick);rewrite(Ykig 13 ls e Tick)in Step.
  first[solve[intros r t n Ev N Cost;refine(Step(raised 13 y)(Yvq 13 _ _ _ _ Ry)r(raised 13 t)n(YBl 13 _ _ _ _ Ev N)N _);rewrite Y1Y;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)] ] |solve[destruct(Step(raised 13 y)(Yvq 13 _ _ _ _ Ry))as(OldBound&QuickBound);split;intros r t n Ev N Cost; [refine(OldBound r(raised 13 t)n(YBl 13 _ _ _ _ Ev N)N _) |refine(QuickBound r(raised 13 t)n(YBl 13 _ _ _ _ Ev N)N _)]; (rewrite Y1Y;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)]) ] ].
Qed.
End Qdpa.
Module Qdpb.
Import QcVb Qra QCp.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU Qan Qah QQ QbF Qac Qai QJ QbR Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QSs QD3 Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab Qaf QJ QY Qby Qak QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR Qkx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QcrA Qcqq QdRy QdS0 QdS3 QdS2 Q39 SiteTracker Qcrn Qcr8 Qcr2 QdSF QdRz Q7S.
Import lemmas.
Import Qaq Qcr6 QcB Qan QSC Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yee caller.
Hypothesis Work:Ya1 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjDV O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb9 caller q x ->lreach Yee caller q x ->CreditInv x ->YJ q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyf start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(QcrA.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(Ybz _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex))Here En)as At.
pose proof(YN _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex)))as C.
destruct(Yl0K input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKy O item bs arr tx msg(YyY bo rcs j).
Hypothesis Scratch:Yb5 caller YcZ YcY YG.
Lemma credit_first(x y:S):reached Yb9 caller sender_credit x ->lreach Yee caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QSC.sender_operand;YiqF "gra"]).
destruct(YjCf(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YJ sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjDc O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yaa _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjBL O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl0P create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl0N input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yee caller q x ->YJ q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YVi ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjDY O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YN _ _(proj1 mapped0)_ _ Rc) (conj(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qai Qak Qem QeN Qcl Qcn Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QcJ Qai QdJE QdQv QdQu Q7s Q3l QdQr Qaf Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 Qav QcK QcR.
Import FrameIterationWork Qa3 QdRF.
Import words.
Import QdRH QdRJ QdRK QdRr QdRe.
Import finite_map.
Import Q7S QdP0 QdPE Qa5 QU QdS4 Qd9O Qd8A Qab.
Import words.
Import QdSE QdSO QdSI.
Import QdU1 QdpZ QdRz QdSD QdSF QdS6 IRBackCapBuilderShift.
Import Qdpa QbF8 QSs Qca.
Definition erase_mark(p:prog 64):=Yj2 p(Yh guestFn_clear_account_preserving_balance).
Definition erase_free(f:mlstring):=negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"])f).
Definition pre_erase(f:mlstring):=negb(bool_decide(f=YDe true)).
Example via_tx:forallb(YqG[strlit "process_transaction"]erase_mark pre_erase)(functions guestAst)=true/\ excludes_site erase_mark pre_erase QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(YaD erase_mark erase_free)(functions guestAst)=true/\ forallb(fun q=>negb(erase_mark q))(Qca.subs Yae)=true/\ forallb(fun f=>erase_free f||bool_decide(f=YDe true))(Qca.callees Yae)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem live_clears:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yh guestFn_clear_account_preserving_balance)e ->cheap_destroys(Yh guestFn_clear_account_preserving_balance)e).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn live_writer)).
intros input ctxt s0 k(Facts&Work)e Path.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Mark:erase_mark(Yh guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(YmO[strlit "process_transaction"]erase_mark pre_erase(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdF0.YXr x _ args b ls rt Yae Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed&No&Calls).
destruct(YfVk _ _ _ _ Inside)as[L|(a&z&g&xs&p&ys&sh&L&H&Ent&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qca.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+pose proof(Ydb _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(YeI _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaR _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u(reached_trans _ _ _ _ _ _ Rest R)).
Qed.
End Qdpb.
Module Qdpc.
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
Import QT QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Quc Qak Qaf QCZ QdPx QdPy QdPz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdQ0 QdTk QdTo QdTn QvJ Qcz.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YRn scan_base.
Lemma builder_add d:YRn(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YRn scan_base);unfold YRn.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->forall d,(forall z,reached Yae sys Ybf z ->room sys<=room z+d) ->Ybt tx_rate Yae sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(YkvS Ycn Yei) (Yab _ _(YkvQ Ycn Yei)(Yab _ _(transaction_delta Ycn Yei)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR tx_rate s YhQ(fixed_builder+scan_byte*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YGH witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YlS _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qdpc.
Module Qdpd.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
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
Import QN QT QG QJ Qay.
Import QdPX QdPa QdW1 QdOv QFv Qjq Qfl Qcl Qcn QcR Qej QdOu QdOx QdPO QbM Qhf Qcg Qj2.
Import QdW2 QdW3 QdpU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdW4 Qdkm Qdkl.
Definition band_tx_rate:N:=3000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YQz)deletion_row(Y1t item_price)live_row YksU.
Print del_paid_price.
Lemma del_paid_is:paid_scan(below(strlit "i")YQz)deletion_row(Y1t item_price)live_row YksU=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>Ybt band_tx_rate QG.entry_call(set_clock k s0)QdOv.YMZ del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>YkqE(set_clock k s0)YksU))by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Ykry A B) (Yab _ _ Dels(Yab _ _ live_clears Qdpb.live_clears))))).
intros input ctxt s0 k(Facts& (L&_) &Count&Live&Quick);unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(YBK QG.entry_call(set_clock k s0)Ysn L)as E.
rewrite<-del_paid_is;refine(del_loop_swept _ M item_price live_row YksU _ Quick Count _ _).
- vm_compute;reflexivity.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl83 rt item_price D Yl8A).
- exact(YlUO _ _ L Live).
Qed.
End Qdpd.
Module Qdpe.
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
Import QT QN QbM.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg.
Open Scope N_scope.
Import QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Quc Qak Qaf QCZ QdPx QdPy QdPz.
Open Scope N_scope.
Import QdQ0 QdTk QvJ Qcz.
Import QdWs IRPreSettled Qdgf Qdgi Qdgh.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition fixed_builder:N:=Eval vm_compute in YRn scan_base.
Lemma builder_add d:YRn(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YRn scan_base);unfold YRn.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->forall d,(forall z,reached Yae sys Ybf z ->room sys<=room z+d) ->Ybt YlQb Yae sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(YkvS Ycn Yei) (Yab _ _(YkvQ Ycn Yei)(Yab _ _(transaction_delta Ycn Yei) (Yab _ _ economical_rate YlQV)))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Bound s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR YlQb s YhQ(fixed_builder+scan_byte*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta YlQb sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YGH witness_rate YlQb x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YlS _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(reached_trans _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
  End Facts.
Print fixed_builder.
Print scan_base.
End Qdpe.
Module Qdpf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Q29 QU.
Import asm.
Import QaGN QeL QaGP.
  Theorem Ylal {F}(s u:state 64 F)keys n:Ya s(strlit "nkeys")n ->52*w2n n+8<dimword 64 ->mapped s ->Yn s keys ->2701132496<=w2n keys ->w2n keys<=w2n Yy ->child_run YwB s Ybxc u ->w2n n<=4839567.
Proof.
intros Nk Small M H Bottom Fit Edge.
destruct(Ymq _ _ _ _ _ _ _ _ s u Ybxn(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YB5 _ _ _ _ V)as(p&r&Prod&Eight& ->).
cbn[eval]in Eight;injection Eight as<-.
cbn[eval extra.OPT_MMAP]in Prod;rewrite Nk in Prod;injection Prod as<-.
assert(Bytes:w2n((n*n2w 52)+n2w 8)%w=52*w2n n+8).
{ rewrite<-(n2w_w2n n)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;lia. }
unfold lookup_code in L;rewrite(proj1 M),Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite Bytes in Space;change(w2n Yy)with 2952790016 in Lim;lia.
Qed.
End Qdpf.
Module Qdpg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QhN QkC QET Qh5 QqO Q2a QWQ.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG.
Import QcGR QcGS Qb3d QaA QcGU QcGV QcGN QbY9 QcGT QhN Q2a QUt QVw QcGP QoN Qlf QQG QcGB QbL QcGQ QgG Qbd QaW QcF4 QS2 QET Qr5 QWQ QG QJ QN QT QU QQ QY Qaw Qah Qai QaI Qak QbY Qc4 QZ Qae Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY Qae.
Import QET Qak Qnx Qc4 QaA Qai QcGR QbL QcGW QcGi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(YfK "price")Yfk(Ydv false)=Some Ygv/\ spine_slot Yfk(strlit "tx")(Ydv false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Ylam input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->Yhma e bs pl rows n bo arr/\Yql e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\ YW4 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ (YgPK e decoded(fun key=>w2n YG<=w2n key) /\YhmV e decoded ts) /\2701132496<=w2n decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhnV input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YhmU input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yds bo arr) ->Yn0(YhmT bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YIZ e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhmb e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhmO e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yds bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YD,Yds;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbP _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YD;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yl;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(YhmZ start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|change(2701132496<=w2n bs)in Sponge;lia].
exact(YhmY en e decoded hp next ef esp _(YhmK start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End Qdpg.
Module Qdph.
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
Import Qc3z QSB QbY QT QU Qaw QJc QqO QuY Qah QaI QcII QQ Qai QJ QnE Qab QXX QY QN QG QcIL QcIP QkP Q6K Q1J QKn Qc3y QkV QZ Qh5.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUh Q5d QcGg QcvR QTi QUX.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qdpg QdOp.
Import Qby QGI QaQ QdO Qah Qai QQ QG QN QJ QY Qae QaT Qat Qas QZ Qab QU ProtectedGlobal Qaw QT QaI Q8Z Q8d QaM QFu QkC Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QcFD QaXe QWx QiZ QcGg QcGX Qs9 QaP.
Import QQG QaX Qbw QnE Qvy QkP QWA QKG Q4f QPM Qb1J Qhv.
Definition Ylan {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,2701132496<=w2n tx/\Ycq8 u tx/\Yl u tx 216=panSem.Word(n2w m)).
Theorem Ylao input ctxt s0 k cut u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Ymw start(cut+1) ->Yfe start(cut+1) ->Yhq start(cut+1) ->reached QG.entry_call start YoR u ->cut+1<=clock u ->Yn u array ->Ylan u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
destruct(Ykp8 start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjMh input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLH start init0 M Seen)as(b3&At&ToLoop).
pose proof(YeT start b b3(proj1 M)Rb At)as<-.
pose proof(Yas _ _ _ _ ToEn).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(Ykp7 input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(proj1(Span iter T R))).
destruct(Ylam input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor).
assert(Re:reached QG.entry_call start YeH e).
{ eapply reached_trans;[exact Ren|rewrite Yh8U;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YhnO start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;exact(conj Floor(conj(proj1 Ku)Field)).
Qed.
End Qdph.
Module Qdpi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX QZ Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QWx QaXe.
Lemma Ylap {F}(s:state 64 F)tx hp n:2701132496<=w2n tx ->Ycq8 s tx ->Yl s tx 216=panSem.Word(n2w n) ->Yn s hp ->w2n hp+(n+1)*8<=2952790016 ->n<=7864300.
Proof.
intros Low(p&c&ws&_&H&_&_&_& (a&f&sp& (A&_) &_&_&Top) &Bot)N Hptr Fit.
unfold Yn in Hptr;rewrite Hptr in A;injection A as<-.
rewrite N in H;injection H as<-.
destruct(N.le_gt_cases n 7864300)as[Yes|No];[exact Yes|].
assert(V:w2n(@n2w 64 n)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(n<18446744073709551616);lia]).
rewrite V in Top,Bot.
pose proof(Top(n2w 0)ltac:(change(0<n);lia))as BaseP.
specialize(Bot(n2w 0)ltac:(change(0<n);lia)).
specialize(Top(n2w 7864300)ltac:(change(7864300<n);lia)).
unfold Ymu in Bot,Top,BaseP.
rewrite<-(n2w_w2n p),word_mul_n2w,!word_add_n2w,w2n_n2w in Bot,Top,BaseP.
change(2701132496<=w2n tx)in Low.
change(w2n tx+400<=(w2n p+16)mod 18446744073709551616)in Bot.
pose proof(w2n_lt p)as L;change(w2n p<18446744073709551616)in L.
assert(B:w2n p+16<18446744073709551616).
{ destruct(N.lt_ge_cases(w2n p+16)18446744073709551616);[assumption|].
rewrite N.mod_eq in Bot by discriminate.
pose proof(N.div_le_lower_bound(w2n p+16)18446744073709551616 1 ltac:(discriminate)ltac:(lia));lia. }
rewrite N.mod_small in Bot by exact B.
change((w2n p+16)mod 18446744073709551616+8<=w2n hp)in BaseP;rewrite N.mod_small in BaseP by exact B.
change((w2n p+188743216)mod 18446744073709551616+8<=w2n hp)in Top.
destruct(N.lt_ge_cases(w2n p+188743216)18446744073709551616).
- rewrite N.mod_small in Top by assumption;lia.
- lia.
Qed.
End Qdpi.
Module Qdpj.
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
Import QHB Qa1 QU QaM Qa5 Qda QJ.
Local Opaque evaluate Yi.
Import QaZ QaB Q6N Qfj Q3N QQ Qbb QWx Qa7W.
Lemma Ylaq {F} (s t:state 64 F)ret n r ws:Ya s nkey n ->Ya s recipient r ->Ya s YbAj(n2w(YbAp ws)) ->evaluate(YbA6,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+YbAp ws)*16+(12000+w2n r)))].
Proof.
intros Nn R Tok E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&A&B&_).
cbn[eval OPT_MMAP]in A;change(eval s(loc "data_n")=Some(ValWord n))in Nn.
change(FLOOKUP(locals s)(strlit "data_n")=Some(ValWord n))in Nn;rewrite Nn in A;injection A as<-.
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z&C&D&_).
cbn[eval OPT_MMAP set_var set_locals locals]in C;rewrite !FLOOKUP_UPDATE in C.
unfold Ya,YbAj in Tok;rewrite Tok in C;injection C as<-.
lazymatch type of D with evaluate(_,?st)=_=>set(base:=st)in*end.
assert(Rec:Ya base recipient r)by(unfold base,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact R).
assert(Total:Ya base(strlit "total_floor_tokens") ((n*n2w 4)+n2w(YbAp ws))%w).
{ unfold base,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yao1 base z ret r _ Rec Total D)as H.
destruct H as(v& ->);exists v;f_equal.
rewrite<-(n2w_w2n n)at 1;rewrite<-(n2w_w2n r)at 1.
repeat rewrite(proj1 WORD_ADD_0);repeat first[rewrite word_mul_n2w|rewrite word_add_n2w].
replace(w2n n*4)with(4*w2n n)by lia;reflexivity.
Qed.
Lemma Ylar {F} (s t charge:state 64 F)ret:eval s(YxT 0)=Some(ValWord(n2w 0)) ->evaluate(YbAO,s)=(Some(panSem.Return ret),t) ->caller_path fee_mark YbA7 charge YbAO s ->Ya charge YbAj(n2w 0).
Proof.
intros Tag E Path;rewrite access_segment_shape in E,Path.
destruct(returned_decl _ _ _ _ _ _ _ E)as(a&end_& [= <-] &A&_).
destruct(returned_decl _ _ _ _ _ _ _ A)as(b&z& [= <-] &B&_).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Fields:forall off,eval start(YxT off)=eval s(YxT off)).
{ apply YbA9;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(SkipBranch:evaluate(If YbAs YbAr Skip,start)=(None,start)).
{ rewrite evaluate_eqn;cbn[evaluate_body YbAs eval];fold(eval start(YxT 0));rewrite Fields,Tag.
change(evaluate(Skip,start)=(None,start));rewrite evaluate_eqn;reflexivity. }
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,SkipBranch in B.
destruct(YaG YbAt _ _ _ _ eq_refl B)as(after&Pay&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&final& [= <-] &End&_).
lazymatch type of End with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:caller_path fee_mark YbA7 entry(Dec access_key One(Const(n2w 0))(Dec YbAj One(Const(n2w 0)) (Seq(If YbAs YbAr Skip)(Seq YbAt YbAw))))s).
{ unfold start in*;unfold entry;eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply Yxi;[reflexivity|exact SkipBranch|];eapply Yxi;[reflexivity|exact Pay|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity. }
rewrite<-(YbAy _ _ _ _ _ Enter _ Path).
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(locals after)YbAj=Some(ValWord(n2w 0))).
rewrite(QaN.Ybg YbAj YbAt eq_refl _ _ _ Pay Logic.I).
unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ylas {F} (s t:state 64 F)ret:mapped s ->evaluate(Yanz,s)=(Some(panSem.Return ret),t) ->exists ws n r v,YbAu s ws/\ (eval s(YxT 0)=Some(ValWord(n2w 0)) ->ws=[]) /\ n<=Yko 1/\r<=12000/\ ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*n+YbAp ws)*16+(12000+r)))].
Proof.
intros M E;destruct(YbBN _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(Yhh _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ma':mapped a)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
destruct(YbAx a z ret Ma' Seg)as(ws&q&fin&Receipt&Qpath&_&_&_&Tok).
pose proof(YbAy _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YbAu a widths/\ (eval a(YxT 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge YbAj(n2w(YbAp widths))).
{ destruct(classical_dec(eval a(YxT 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(Ylar a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws&Receipt&Chose&Tok).
destruct(YaG YbA4 YbA6 charge last ret eq_refl Work)as(mid&B&Tail).
destruct Prices as(Nn&_&Rec&_&Size&_&Cap&_).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaN.Ybg nkey YbA4 eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaN.Ybg recipient YbA4 eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid YbAj(n2w(YbAp ws)))by(unfold Ya;rewrite(QaN.Ybg YbAj YbA4 eq_refl _ _ _ B Logic.I);exact Tok).
destruct(Ylaq mid _ ret n r ws Nmid Rmid Tmid Tail)as(v&Value).
assert(Fa:forall off,eval a(YxT off)=eval s(YxT off))by(apply YbA9;[exact TxA|exact Ma|exact(YbH _ _ _ _ R)]).
exists ws,(w2n n),(w2n r),v;split;[|split;[rewrite<-(Fa 0);exact Chose|auto]].
unfold YbAu in*;destruct Receipt as[(-> &Tag)|(p&k&Addr&Nrows&Rows)].
- left;rewrite<-Fa;auto.
- right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows.
Qed.
End Qdpj.
Module Qdpk.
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
Import QeM QHB Qiv QU QaM Qak QJ QBe.
Local Opaque evaluate Yi.
Import Qfj Q3N QQ QWx Qdpj Q0P QZ Qo0 Q6Q.
Theorem Ylat {F} (s t:state 64 F)tx ret p count widths:Ya s(strlit "tx")tx ->mapped s ->evaluate(Yao8,s)=(Some(panSem.Return ret),t) ->eval s(YxT 0)<>Some(ValWord(n2w 0)) ->Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word count ->list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros Tx M Run Tag Base Num Len Keys Stored;pose proof(proj1 M)as C.
destruct(YaMi _ _ _ C Run)as(gas&reg&fl&_&Val&_&_&Limit).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&val&z&endst&Args&L&R&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Yanz,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YbA8 s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(Ylas child z val M Calc)as(ws&n&r&v&Receipt&_&Data&Rec& ->).
pose proof(YbB1 _ _ Receipt)as Rows.
assert(Same:widths=ws).
{ destruct Receipt as[(_&Zero)|(q&m&Q&NumM&Cells)].
- exfalso;apply Tag;rewrite<-(YbA9 child s(eq_trans Local(eq_sym Tx))eq_refl eq_refl 0);exact Zero.
- pose proof(YbDA _ _ _ _ Local Q)as Bq.
pose proof(YbDA _ _ _ _ Local NumM)as Bm.
change(Yl s tx 208=panSem.Word q)in Bq;change(Yl s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
eapply YbCS;[exact Cells|exact Stored|exact Len|intros;reflexivity]. }
subst ws.
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u&last&_&Slots&End).
apply Yvs in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as<-;unfold YaMh in Val;injection Val as _<-.
change(Yko 1)with 31104957929 in Data;change(Yko 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec Len.
change(w2n(n2w((4*n+YbAp widths)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold YbAp in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
End Qdpk.
Module Qdpl.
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
Import QU QaM Qak QJ QBe.
Local Opaque evaluate Yi.
Import Q3N QQ QWx QZ Qo0.
Import Qdpk QS2.
Theorem Ylau {F} mark target(u s:state 64 F)tx p count widths:mapped s ->Ya s(strlit "tx")tx ->mark Yaet=false ->caller_path mark target u Yaet s ->eval s(YxT 0)<>Some(ValWord(n2w 0)) ->Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word count ->list.LENGTH widths=w2n count ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->12000+1280*w2n count+2048*slots widths<=16777216.
Proof.
intros M Tx No Path Tag Base Num Len Keys Stored.
unfold Yaet in No,Path.
destruct(YSE _ _ _ _ _ _ _ _ _ No Path)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yi(strlit "validate_transaction")=Some([(tx_key,One);(Y4q,One)],(Yao8,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
pose proof(YbA8 s _ _ _ _ _ _ _ Args D(proj1 M)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
refine(Ylat child z tx v p count widths Local M Calc _ Base Num Len Keys Stored).
rewrite(YbA9 child s(eq_trans Local(eq_sym Tx))eq_refl eq_refl 0);exact Tag.
Qed.
End Qdpl.
Module Qdpm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ Qnx QN QT Qac QY QU Qak QWQ QcA Q93 Qbl QS2 QaM QFu QkC Qaj ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import Qdpl Qo0 QWx QZ Q0P.
Local Abbreviation charge:=(YfK "intrinsic").
Definition Ylav {F}(s:state 64 F)tx:=Yl s tx 0<>panSem.Word(n2w 0) ->forall p n widths,Yl s tx 208=panSem.Word p ->Yl s tx 216=panSem.Word n ->list.LENGTH widths=w2n n ->slots widths<=92274688 ->stored_widths(memory s)p 0 widths ->12000+1280*w2n n+2048*slots widths<=16777216.
Lemma Ylaw:first_before charge price(Ydv false)=Some Yaet/\ spine_slot price(strlit "tx")Yaet=true/\ YmY validation(before_mark price Yaet)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylax {F}(start m p:state 64 F)tx:mapped start ->reached QG.entry_call start(Ydv false)m ->caller_path price Ygv p(Ydv false)m ->Ya p(strlit "tx")tx ->Ylav p tx.
Proof.
intros M R Path Name Tag a n widths Base Count Len Keys Stored.
destruct Ylaw as(First&Slots&Read).
destruct(YxQ charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(Yzk _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfS _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact YaeQ).
pose proof(YgH _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold Yl in Tag,Base,Count;rewrite Mem in Tag,Base,Count,Stored.
refine(Ylau price Ygv p s tx a n widths Ms Tx eq_refl Tail _ Base Count Len Keys Stored).
intro Zero;exact(Tag(YbDA _ _ _ _ Tx Zero)).
Qed.
End Qdpm.
Module Qdpn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ QN QT Qak QaM QFu Qae ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import Qo0 QWx QZ Qdpm Qaa QaXe Q1G.
Definition priced_rows {F}(s:state 64 F)tx:=exists a n widths,Yl s tx 208=panSem.Word a/\Yl s tx 216=panSem.Word n/\ list.LENGTH widths=w2n n/\stored_widths(memory s)a 0 widths/\ (Yl s tx 0<>panSem.Word(n2w 0) ->12000+1280*w2n n+2048*slots widths<=16777216).
Lemma price_before {F}(p en:state 64 F)tx hp:Ycq8 en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->Ylav p tx ->priced_rows en tx.
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words Fund.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yl p tx i=Yl en tx i).
{ intros i B;unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact S|]]]].
intros Tag;refine(Fund _ a n widths _ _ Len K _);try(rewrite Header by lia;assumption).
apply(YbCl(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qdpn.
Module Qdpo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa7 QaM.
Import panProps.
Import Q4w QaX QJ Q29 Qo0 QWx Qb2t Qdpn.
Import Q4f QaXe Qad Qae.
Theorem Ylay {F}(s t:state 64 F)tx records array n be key:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n array ->YVx s tx records array array n -> (priced_rows s tx/\Yl s tx 0<>panSem.Word(n2w 0) /\Ycq8 s tx/\Yl s tx 216=panSem.Word(n2w n)) ->follows_route(binding_tail::Ybx6)YoR s YwB t ->exists k,Ya t(strlit "nkeys")(n2w k) /\k<=8186.
Proof.
intros C Hp Fit Small Tx Nl Be Val Low Rows Source(q&u& [= <-] &Edge&Path).
assert(SourceWidths:exists ws,list.LENGTH ws=n/\slots ws<=8186/\stored_widths(memory s)records 0 ws/\ forall i,i<n ->w2n(Ymu records(n2w i))+8<=w2n array).
{ destruct Source as((p&count&ws&P&Q&Len&Stored&Fund) &Tag& (p2&c2&ws2&P2&Q2&_&_&_& (h&fp&sp& (Heap&_) &_&_&Range) &_) &Slot).
rewrite P in P2;injection P2 as<-;rewrite Q in Q2;injection Q2 as<-.
specialize(Fund Tag);assert(Bound:slots ws<=8186)by lia.
unfold Yl in P;rewrite(proj1 Rows)in P;injection P as<-.
rewrite Slot in Q;injection Q as<-;unfold Yn in Hp;rewrite Hp in Heap;injection Heap as<-.
assert(Cast:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;lia).
exists ws;rewrite Cast in Len;split;[exact Len|split;[exact Bound|split;[exact Stored|]]].
intros i I;apply Range;rewrite Cast,w2n_n2w,N.mod_small by lia;exact I. }
destruct SourceWidths as(ws&Len&Max&Widths&Region).
destruct(Ybxh s u array n C Hp Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
exists(slots ws);split;[|exact Max].
assert(Max0:slots ws<=92274688)by lia.
apply(Yekx u t tx records array(Yac array(n2w((n+1)*8)))n be key ws);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Tx.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Val.
- lia.
- unfold YVx in*;rewrite Mem;destruct Rows as(H&R&All);split;[exact H|split;[exact R|]].
intros i I;destruct(All i I)as(B&k&Cell&K);split;[exact B|exists k;split;[exact Cell|lia]].
- rewrite Mem;exact Widths.
Qed.
End Qdpo.
Module Qdpp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ QN QT Qak QaM QFu Qae ProtectedGlobal.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Import QWx QZ Qdpm Qaa QaXe Q1G Qdpn.
Lemma Ylaz {F}(en p:state 64 F)tx hp:Ycq8 en tx ->Yn en hp -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->priced_rows en tx ->priced_rows p tx.
Proof.
intros(b&m&ws&B&M&L&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words(a&n&widths&Base&Num&Len&Rows&Fund).
rewrite Base in B;injection B as<-;rewrite Num in M;injection M as<-.
unfold Yn in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yl p tx i=Yl en tx i).
{ intros i Bound;unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[|exact Fund]]]].
apply(YbCl(memory en));[exact Rows|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qdpp.
Module Qdpq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QhN QkC QET Qh5 QqO Q2a QWQ.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG.
Import QcGR QcGS Qb3d QaA QcGU QcGV QcGN QbY9 QcGT QhN Q2a QUt QVw QcGP QoN Qlf QQG QcGB QbL QcGQ QgG Qbd QaW QcF4 QS2 QET Qr5 QWQ QG QJ QN QT QU QQ QY Qaw Qah Qai QaI Qak QbY Qc4 QZ Qae Qab Qnx Qh5 Qas QaM.
Import Parameters.
Import Qas QG QN QT QJ QQ QY Qae.
Import QET Qak Qnx Qc4 QaA Qai QcGR QbL QcGW QcGi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(YfK "price")Yfk(Ydv false)=Some Ygv/\ spine_slot Yfk(strlit "tx")(Ydv false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Import Qdpm Qdpn QcGM.
Theorem Ylb0 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=YgP first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->guard init) -> (forall u v r,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter) ->reached QG.entry_call start Yae en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YoE start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->Yhma e bs pl rows n bo arr/\Yql e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\ YW4 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ (YgPK e decoded(fun key=>w2n YG<=w2n key) /\YhmV e decoded ts) /\2701132496<=w2n decoded/\ priced_rows en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycd _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhnU _ _ Fresh);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhls start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhnV input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydv false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YhmU input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yds bo arr) ->Yn0(YhmT bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YIZ e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhmb e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhmO e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yds bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YD,Yds;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbP _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YD;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yl;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(YhmZ start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
split;[|split;[change(2701132496<=w2n bs)in Sponge;lia|]].
2:{ assert(TpName:Ya p(strlit "tx")decoded).
{ unfold Ya in Et|-*;rewrite(Yzk _ _ _ _ _(strlit "tx")Tail eq_refl)in Et;exact Et. }
destruct(YhmI start en lower decoded M At Te Input Named)as(_&Pre&_).
refine(price_before p en decoded hp Pre(proj1 Ap)_(Ylax start m p decoded M Rm Head TpName)).
intros a Lo Hi;apply PriceWords;[lia|right;lia|exact Hi]. }
exact(YhmY en e decoded hp next ef esp _(YhmK start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
End Qdpq.
Module Qdpr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QJ Qaf QN QT QU QaM QbXp Q4f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbg QZ QaX QbN Qdd Qep QbC QSg QbY7.
Lemma Ylb1 {F}(s z:state 64 F)val tx:Ya s(strlit "tx")tx ->evaluate(Yh guestFn_tx_has_access_list,s)=(Some(panSem.Return val),z) ->Yl z tx 0=panSem.Word(n2w 0) ->val=ValWord(n2w 0).
Proof.
intros Name E;unfold guestFn_tx_has_access_list,Yh in E.
rewrite evaluate_eqn in E;cbn[body evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;remember(panLang.Load One(Op Add[Var Local(strlit "tx");panLang.Const(n2w 0)]):exp 64)as arg in E;cbn[eval ValWord]in E.
destruct(eval s arg)as[[[w]| |]|]eqn:R;try discriminate E.
subst arg;destruct(YMg s(strlit "tx")0 w R)as(t&T&Cell).
unfold Ya in Name,T;rewrite Name in T;injection T as<-.
unfold ValWord in E;match type of E with context[negb ?x]=>destruct(negb x)eqn:D end;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;unfold fix_clock in E;cbn beta iota in E.
- injection E as<- <-;intro G;change(Yl s tx 0=panSem.Word(n2w 0))in G;rewrite Cell in G;injection G as ->;vm_compute in D;discriminate D.
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as<- <-;intros;reflexivity.
Qed.
Theorem Ylb2 {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YoR s ->Ya s(strlit "nal")(n2w 0) \/exists tx n,Ya s(strlit "tx")tx/\Ya s(strlit "nal")n/\Yl s tx 216=panSem.Word n/\ Yl s tx 0<>panSem.Word(n2w 0).
Proof.
intros C At;destruct(YeX _ _ _ _ _ _ access_count_route C At)as(en&Seen&b&a& [= <-] &D&f&u& [= <-] &Call&q&last& [= <-] &Edge&_& <-).
pose proof(YN _ _ C _ _ Seen)as Ce.
pose proof(YgPG _ _ _ _ D)as ->.
destruct(Ymq _ _ _ _ _ _ _ _ _ _(proj2 access_count_route) (Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi)Call)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Eval& ->).
assert(Ne:YgPD<>YoR)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(YcHG YgPD YoR _ _ Ne Edge)as Run.
unfold YgPD in Run;destruct(YrC _ _ _ _ Run)as[(w&Test&Non&SetRun)| ->].
- destruct(Yc5 _ _ _ _ SetRun)as(v&Read& ->);destruct(YgT _ _ _ Read)as(n& ->).
destruct(YMg _ _ _ _ Read)as(tx&Tx&Cell).
right;exists tx,n;split;[unfold Ya in Tx|-*;cbn[set_var set_locals locals]in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply YaS|split;[exact Cell|]]].
intro G;change(Yl z tx 0=panSem.Word(n2w 0))in G.
unfold Ya in Tx;cbn[set_var set_locals locals]in Tx;repeat rewrite FLOOKUP_UPDATE in Tx;change(FLOOKUP(locals en)(strlit "tx")=Some(ValWord tx))in Tx.
change(OPT_MMAP(eval(set_var(strlit "nal")(ValWord(n2w 0))en))[Var Local(strlit "tx")]=Some vs)in Args.
assert(Arg:eval(set_var(strlit "nal")(ValWord(n2w 0))en)(Var Local(strlit "tx"))=Some(ValWord tx))by exact Tx.
cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "tx_has_access_list")=Some([(strlit "tx",One)],(Yh guestFn_tx_has_access_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yi),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(V:val=ValWord(n2w 0)).
{ eapply Ylb1;[|exact Eval|exact G]. unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
subst val.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Test;injection Test as Eq;apply Non;exact(eq_sym Eq).
- left;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdpr.
Module Qdps.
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
Import Qc3z QSB QbY QT QU Qaw QJc QqO QuY Qah QaI QcII QQ Qai QJ QnE Qab QXX QY QN QG QcIL QcIP QkP Q6K Q1J QKn Qc3y QkV QZ Qh5.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QUh Q5d QcGg QcvR QTi QUX.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QdOp.
Import Qby QGI QaQ QdO Qah Qai QQ QG QN QJ QY Qae QaT Qat Qas QZ Qab QU ProtectedGlobal Qaw QT QaI Q8Z Q8d QaM QFu QkC Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QcFD QWx QiZ QcGg QcGX Qs9 QaP.
Import QQG QaX Qbw QnE Qvy QkP QWA QKG Q4f QPM Qb1J Qhv Qdpn Qdpp Qdpq Qdpr QbYF QcGM.
Definition funded_count {F}(u:state 64 F) :=exists m,Ya u(strlit "nal")(n2w m) /\(m+1)*8<dimword 64/\ (0<m ->exists tx,Ya u(strlit "tx")tx/\priced_rows u tx/\Yl u tx 0<>panSem.Word(n2w 0) /\Yl u tx 216=panSem.Word(n2w m)).
Theorem Ylb3 input ctxt s0 k cut u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->Ymw start(cut+1) ->Yfe start(cut+1) ->Yhq start(cut+1) ->reached QG.entry_call start YoR u ->cut+1<=clock u ->Yn u array ->funded_count u.
Proof.
intros D start U P Systems Txs Rest Ru Time Hp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
destruct(Ykp8 start u M Ru)as(en&mid&e&Ren&Fresh&Way&Tail).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Te.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Way))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tn.
destruct(YjMh input ctxt s0 k en(cut+1)D U P Systems Txs Ren ltac:(lia))as(b&bo&arr&pl&rows&n&bs&ws&Rb&Pl&_&_&Places&Sponge&Cat&St).
pose proof Places as(b2&_&_&_&_&Sw&Low&_&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en M Ren)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLH start init0 M Seen)as(b3&At&ToLoop).
pose proof(YeT start b b3(proj1 M)Rb At)as<-.
pose proof(Yas _ _ _ _ ToEn).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ ToLoop));lia. }
pose proof(Rest b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(Hist&Gap&Span).
pose proof St as(((Cat2&_) &_) &_).
destruct(Ykp7 input ctxt s0 k b bo arr pl rows n bs ws cut en bo D U P Rb Pl Cat Low Sw Ren ltac:(lia)ltac:(pose proof(proj2 Cat2)as((idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&_& (N&_) &_) &_);exact N)Hist Gap)as(Init&Body&Mb&Seed&Sp&BsBo&BoArr&KeyEnd& (KW&RetAt) &Bs88&BeforeKey&KeyBound&Rows0).
assert(Input:forall iter,cut+1<=clock iter ->reached QG.entry_call start YdC iter ->YyQ iter)by(intros iter T R;exact(proj1(Span iter T R))).
destruct(Ylb0 input ctxt s0 k b en mid e(cut+1)bs pl rows n bo arr ws D U P Init(fun u0 v r R0 E0 T0=>Body u0 v r R0 E0 ltac:(lia))Input Ren Fresh Way ltac:(lia)Mb Seed Low Sp BsBo BoArr KeyEnd)as(_&_&_&_&tx&ts&Name&Ne&H&_&Keep& (Keys&Band) &Floor&Price).
assert(Re:reached QG.entry_call start YeH e).
{ eapply reached_trans;[exact Ren|rewrite Yh8U;eapply reached_trans;[|exact(cut_path_reaches _ _ _ _ _ Way)]].
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
destruct(YhnO start en e u(cut+1)tx ts array M B U P Input Ren ltac:(lia)Name H Re Ne(proj1 Keys)Band Keep Tail Time Hp)as(Nu&Ku&m&Nal&Size&Rows).
exists m;split;[exact Nal|split;[exact Size|]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx;split;[exact Nu|split].
- destruct(YhmI start en(cut+1)tx M Ren ltac:(lia)Input Name)as(_&Pre&_).
pose proof(Ylaz en e tx ts Pre H Keep Price)as Pe.
pose proof(proj1 Keys)as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
exact(Ylaz e u tx old(proj1 Keys)(proj1 Ptr) (fun a _ End=>YgPT start e u a old M Re Tail(proj1 Ptr)End(proj1(proj2 OrdE)))Pe).
- split;[|exact Field].
destruct(Ylb2 start u(proj1 M)Ru)as[Zero|(t&w&Tx&_&_&Tag)].
+unfold Ya in Zero,Nal;rewrite Nal in Zero;injection Zero as Eq;rewrite N.mod_small in Eq by lia;change(m=0)in Eq;lia.
+unfold Ya in Tx,Nu;rewrite Nu in Tx;injection Tx as<-;exact Tag.
Qed.
End Qdps.
Module Qdpt.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ Qak Qad QvP Qh5 Qaf.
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
Import Qsj QlT Qyj Qaw QFF QSB QvG QbL.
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
Import QG QQ QaM QcJ Qak QJ Qab Qaw Qsj Q8z QJ3 QDo QvG QTO QeW.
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
Import Qby QaQ QdO QQ QG QJ Qaf Qae QaT Qat Qas Qab QU Qad ProtectedGlobal Qaw QT QaM Qak QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv Qb3E QbY QIu QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QcGe QaX QWA QbYE Q4f QPM Qb1J Qcl Qcn QcR Qej QrC QWQ Q29 Qb2q Qcy Qb6 QbL QTO Qfd QdOq QdOr QdOt Q8S Qj2 QdOu.
Open Scope N_scope.
  Import Qdpo Qdps.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start YoR u ->0+1+1<=clock u ->Yn u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(Yvd input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(Ylb3 input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,Ykpf m goal YFu YoR ->spine_slot m(strlit "nal")Y06=true ->m YoR=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,Ykpf m goal(YfK "al_keys")YwB ->spine_slot m(strlit "nkeys")YwB=true ->goal<>YwB ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkpB covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yaa _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start YoR u ->Yn u array ->YhnI u array).
{ intros u array Ru Hp;apply(YkpC 2 start u array);refine(Rows0(Ycw 2 u)array(Yg3 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(Ykpg start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybxk start u YoR M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:funded_count u)by exact(Decoded(Ycw 2 u)array(Yg3 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold YoR in P0.
inversion P0;subst;[exfalso;unfold YoR in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ Y06 _|-_=>assert(Edge:child_run YoR u Y06(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold YoR;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybxh u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&_& (p&c&ws&_&Q&_&_&Fund) &Tag&Field).
rewrite Field in Q;injection Q as<-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(Ykpg start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeX _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybxk start u YoR M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(Yeku u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
assert(Ct:funded_count u)by exact(Decoded(Ycw 2 u)array(Yg3 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n' &Nal' &Fit' &Rows').
unfold Ya in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0&Tx' &Price&Tag&_).
unfold Ya in Tx';rewrite Tx in Tx';injection Tx' as<-.
exact(Ylay u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(conj Price(conj Tag(conj Wide Slot216)))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path Slot);exact Kc.
+exact Lc.
Qed.
  Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Ykpt warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykpu(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Ykpt copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykpw(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u Ykps s ->q<>Ykps ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Ykpt Ykpn Ykps)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykpv(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Ykpt warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykpx as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Ykpt copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykpy as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Ykpt Ykpn Ykps)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ykpz as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:YbZ QG.entry_call start warm_body row ->YbZ QG.entry_call start warm_loop(scan_cost(below(strlit "i")Ykpo)warm_body row(address_limit+1)).
Proof.
apply YkpF;[discriminate|exact(Ykq1)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold Ykpo in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yceh(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold Ykpo;cbn[eval OPT_MMAP];pose proof(Ykq0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:YbZ QG.entry_call start Y1E row ->YbZ QG.entry_call start copy_loop(scan_cost(below(strlit "i")Ykpp)Y1E row address_limit).
Proof.
apply YkpF;[discriminate|exact(Ykq2)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yceh(strlit "nal")Y1E st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykq0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:YbZ QG.entry_call start Ykpr row ->YbZ QG.entry_call start Ykps(scan_cost(below(strlit "i")Ykpq)Ykpr row slot_room).
Proof.
apply YkpF;[discriminate|exact(Ykq3)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yceh(strlit "nkeys")Ykpr st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykq0 x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
End Loops.
End Qdpt.
Module Qdpu.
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
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qrl QcJq QdJY QdOs.
Import QdOt QdOu.
  Definition Ylb4:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nal"))) (Dec(strlit "acc2")One(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 208)]);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 24)]]) (Dec(strlit "ns")One(panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 16)])) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq YkpY(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))))).
Lemma Ylb5:copy_loop=Ylb4.
Proof. vm_compute;reflexivity. Qed.
Definition Ylb6:N:=2*10^12.
Definition Ylb7(ak k:word 64)m t a:=chain(ak+k*n2w 52)%w 52 m/\a<=1000+3000*m+9000*t.
Lemma Ylb8 t n:t<2^63 ->n<2^63 ->(if word_cmp asm.Less(n2w t:word 64)(n2w n)then n2w 1 else n2w 0:word 64)<>n2w 0 ->t<n.
Proof.
intros T N0 H;rewrite(QdKa.small_less t n T N0)in H;destruct(N.ltb_spec t n);[assumption|contradiction H;reflexivity].
Qed.
Theorem Ylb9 F(s:state 64 F)r n:mapped s ->Ya s(strlit "i")(n2w r) ->Ya s(strlit "nal")(n2w n) ->r<=n ->n<=20000 ->QbT.Ybq s copy_loop Ylb6.
Proof.
intros M Hi Hn Le Small;rewrite Ylb5.
destruct(Yhso F s[strlit "tx";strlit "al_keys";strlit "k"])as(vs&L&En).
destruct vs as[|tx[|ak[|k[|? ?]]]];try discriminate L;clear L.
refine(goes_work F Ykpb 40 Ylb4 s((strlit "i",ValWord(n2w r))::(strlit "nal",ValWord(n2w n))::ZIP([strlit "tx";strlit "al_keys";strlit "k"],[tx;ak;k]))Ylb6(Ykpc F)M _ _).
{ intros x v u A B;cbn[assoc]in A.
destruct(Yc8 x(strlit "i"))as[->|_];[injection A as<-;unfold Ya in Hi;rewrite Hi in B;injection B as<-;reflexivity|].
destruct(Yc8 x(strlit "nal"))as[->|_];[injection A as<-;unfold Ya in Hn;rewrite Hn in B;injection B as<-;reflexivity|].
exact(En x v u A B). }
intros w Ws;clear M Hi Hn En Ws s;unfold Ylb6;change(2*10^12)with 2000000000000.
cbn[ZIP];unfold Ylb4,YkpY,Ykpb.
destruct tx as[[tx]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(Ye2(fun l _ a=>exists m t,l=[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\t<=n/\Ylb7 ak k m t a)).
1:{ exists 0,r;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[exact Le|split;[left;reflexivity|unfold after;lia]]]. }
intros l u a(m&t& -> &Lt&Ch&Co);pose proof(YkpH _ 52 m eq_refl Ch)as Top;unfold YgD in Top.
reduce;split;[cbv beta;unfold Ylb7,after in*;lia|split;intro G;walk].
all:cbv beta;unfold Ylb7 in*.
all:try(apply Ylb8 in G;[|lia|lia]).
all:try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>match E with(strlit "j",_)::(strlit "ns",?ns)::(strlit "acc2",?acc)::_=>apply(Ye2(fun l _ b=>exists m1 jj,l=(strlit "j",ValWord jj)::(strlit "ns",ns)::(strlit "acc2",acc)::[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m1)%w)] /\chain(ak+k*n2w 52)%w 52 m1/\b<=2000+3000*m1+9000*t)); [eexists m,_;split;[reflexivity|split;[exact Ch|unfold after in*;lia]]|]end end).
clear dependent a. intros l1 u1 b1(m1&jj& -> &Ch1&Co1);pose proof(YkpH _ 52 m1 eq_refl Ch1)as Top1;unfold YgD in Top1.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G1;walk].
all:cbv beta;try solve[nums].
all:try(lazymatch goal with S:copied[Val(Word(?x+(?y+n2w ?mm)*n2w 52)%w);_;_]_,C:chain _ 52 ?mm|- exists _ _,_=>exists(mm+1);eexists;split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]];cbn[copied]in S;let P:=fresh "P" in pose proof(YkpR _ _ S ltac:(vm_compute;discriminate))as P;replace(x+(y+n2w mm)*n2w 52)%w with(x+y*n2w 52+n2w(52*mm))%w in P by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia);apply(YkpG _ 52 mm eq_refl C P);change(2^63)with 9223372036854775808;lia end).
exists m1,(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|split;[exact Ch1|nums]]].
}
all:match goal with|- goes _ _(While _ _) (_::_::?R)_ _ _ _ _ _=>apply(Ye2(fun l _ a=>exists t,l=(strlit "i",ValWord(n2w t))::(strlit "nal",ValWord(n2w n))::R/\t<=n/\a<=1000+9000*t)); [exists r;split;[reflexivity|split;[exact Le|unfold after;lia]]|]end.
all:intros ? ? ? (t& -> &Lt&Co);reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try(apply Ylb8 in G;[|lia|lia]);try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E _ ?a0 _ _ _ _=>apply(Ye2(fun l _ b=>l=E/\b=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;try solve[nums]]]end).
all:try(exists(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|nums]]).
Qed.
End Qdpu.
Module Qdpv.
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
Import QG QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QG QJ QaT Qat Qas Qab QU ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 QaP.
Import QaX QWA QPM Qb1J Qlm QdOq QdOr QdOt Q8S Qj2 QdOu.
Open Scope N_scope.
Import QdOr QdOu Qdpt.
  Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Local Definition cursor_at(st:state 64 HostMemory.HostMemory):=exists j n,Ya st(strlit "i") (n2w j) /\Ya st(strlit "nal") (n2w n) /\j<=n/\n<=address_limit.
Lemma YlbA s:reached QG.entry_call start copy_loop s ->cursor_at s.
Proof.
refine(YkpE QG.entry_call start(below(strlit "i")Ykpp)Y1E cursor_at _ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(copy_entry start M q u x R E No)as(Z&y&Ry& ->);destruct(copy_count start Counts _ Ry)as(n&H&Le).
exists 0,n;split;[exact Z|split;[|split;[lia|exact Le]]].
exact(Ykq0 y(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H).
- intros x v t r _(j&n&Hj&Hn&Le&Fit)G Nz _ Run Way.
assert(Small:n<2^63)by(unfold address_limit in Fit;change(2^63)with 9223372036854775808;lia).
assert(En:eval x Ykpp=Some(ValWord(n2w n)))by exact Hn.
assert(Wn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkLG x(strlit "i")Ykpp j(n2w n)v Hj En ltac:(lia)ltac:(rewrite Wn;exact Small)G Nz)as Lt;rewrite Wn in Lt.
pose proof(YasS _ _ _ Ykq2(dec_clock x)(n2w j)Hj)as X;rewrite Run in X.
exists(j+1),n;split;[|split;[exact(Yceh(strlit "nal")Y1E x t r _(proj1(proj2 loop_shapes))Way En Run)|split;[lia|exact Fit]]].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X].
Qed.
Theorem YlbB:YbZ QG.entry_call start copy_loop Qdpu.Ylb6.
Proof.
intros s r t k R Ms;destruct(YlbA s R)as(j&n&Hj&Hn&Le&Fit).
exact(Qdpu.Ylb9 _ s j n Ms Hj Hn Le ltac:(unfold address_limit in Fit;lia)r t k).
Qed.
End Loop.
End Qdpv.
Module Qdpw.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qrl QcJq QdJY QdOs.
  Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl"))) (DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)] (Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]))) (panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",Ye4 push_price)].
Lemma YlbC:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YlbD F:@spec_ok F(strlit "memcpy") (Ye4 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S[Hx Hr].
refine(Qrl.Y78 F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with[_;_;panSem.Val(Word n)]=>Yi0(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold Yi0,YgD;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_lst_push));[tables;[exact(YKj F)|exact(YlbD F)]|exact YlbC|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in*;lia|apply Hr;[unfold push_price,after in*;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,Yi0,YgD in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Yb1 F YA log_loop log_loop_price.
Proof.
refine(Ypa F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(2421*10^18)with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(Ye2(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(YkpH _ 8 m eq_refl Ch)as Top;unfold YgD in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(YkpG _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(Ye2(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End Qdpw.
Module Qdpx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qdy Qc6 QaS Qbq Qg2 QtU Qbl QcA QeT QbN Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QCT QaS Qo8 QaQ QU.
Import asm.
Import QaGN.
Definition YlbE(p:prog 64):=match p with|Seq panLang.Skip(DecCall nm _ _ _ _)=>bool_decide(nm=strlit "ak")|_=>false end.
Definition YlbF:=spine_route YlbE YRB.
Definition YlbG:=fold_left YrI(map strlit["tx_is_blob";"tx_is_setcode";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"msg_new"])YbdS.
Lemma YlbH {F} low:@YtF(YaJ low)F YlbG.
Proof. exact(Yp4 YrI(@YtF(YaJ low)F) (@YE3(YaJ low)(Yts low)F)_ _(YbdT low)). Qed.
Lemma YlbI:unique_route YlbF YlbE YRB Ybeq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlbJ:arena_check YlbG(before_mark YlbE YRB)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlbK {F}(s t:state 64 F)keys n stop:mapped s ->Yn s stop ->w2n keys+52*w2n n+8<=w2n stop<=w2n Yy ->Ya s(strlit "al_keys")keys ->Ya s(strlit "nkeys")n ->follows_route YlbF YRB s Ybeq t ->Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n/\ exists h,Yn t h/\w2n keys+52*w2n n+8<=w2n h<=w2n Yy.
Proof.
intros M Hp Bound Keys Nkeys Path;pose proof(proj1 M)as C.
split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "al_keys")s t YlbI eq_refl C Path);exact Keys|].
split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "nkeys")s t YlbI eq_refl C Path);exact Nkeys|].
pose proof(YtS _ _ YlbE _ _ s t YlbI eq_refl C Path)as P.
destruct(YfS _ _ _ _ _ P)as(z&Run&Eq).
set(low:=w2n keys+52*w2n n+8).
assert(At:YaJ low(globals s))by(exists stop;auto).
pose proof(Yqo _(Yts low)_(YlbH low)_ YlbJ s z None M At Run Logic.I)as H.
pose proof(f_equal snd Eq)as G;change(globals z=globals t)in G;unfold YaJ in H;rewrite G in H;exact H.
Qed.
End Qdpx.
Module Qdpy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaS Qg2 QtU QbN Qpy Qbg Qh1 QiP Qae.
Import alignment.
Import Qo8 Qox QxU Qac QaGA QaRs.
Lemma YlbL {F}(s last:state 64 F)tab m:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->w2n m+176<=w2n tab ->follows_route[binding_tail;seq_second;seq_second]YbdX s Y8T last ->Ybdb last m.
Proof.
intros M Hp Base Lim Al Room Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Ymq _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbXC entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
pose proof(YbdR entry z tab(n2w 20)(n2w 64)_(proj1 M)Hp Lim eq_refl eq_refl ltac:(reflexivity)Body)as Storage.
assert(Init:YaJ 0(globals entry))by(exists tab;split;[exact Hp|lia]).
pose proof(Y4D entry z _ _ 0 YbdZ M Init Body(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(YbdV z tab keys nodes order(n2w 0)20 24 64 Lay Storage Top)as Back.
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>exact(proj1(Ybdc st t tab keys nodes order m(YI _ _ _ _ Body M) (YaS _ _ _)Room(conj Lay H)Empty Back E))end.
Qed.
Theorem YlbM {F}(start last:state 64 F)m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y8T last ->Ya last(strlit "m")m ->Ybdb last m.
Proof.
intros M Base At Msg.
destruct(YeX _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MuMsg:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(YnB _ _ _ _(strlit "m")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof Site as Su;rewrite(proj1 address_constructor_syntax)in Su.
pose proof(reached_child _ _ _ _ _ _ Su Edge)as Bind.
destruct(YbwT start v YbdX M Base eq_refl Bind)as(tab&Hp&Lo&Hi&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(YbdY,u)=(None,v) |- _=>destruct(Ybr _ _ _ _ E)as(_&G);assert(Hu:Yn u tab)by(unfold Yn in*;rewrite<-G;exact Hp);exact(YlbL v last tab m(YI _ _ _ _ E Mu)Hp Lo Hi Al(Yccf start u m tab M Base Site MuMsg Hu)Tail)end.
Qed.
End Qdpy.
Module Qdpz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QZ Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY Qbw Qbg QiP.
Import alignment.
Import QxU.
Local Opaque Yi guestAst evaluate.
Import Qf0 QAG Q8f Q8m QCT QkG QaG9 QaGA Qac Qaac QaaX Qaae QaGB QaGD.
Theorem YlbN {F}(start s t:state 64 F)tab m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YTK s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd1Q s tab ->YbwR s tab ->follows_route[seq_second;seq_second]YTK s Ybeq t ->Ya t(strlit "aa")tab/\Yd1Q t tab/\Yl t m 40=Yl s m 40.
Proof.
intros M Base At Aa Low Table(array&n&A&Nl&Bound)Prefix.
pose proof(path_mapped _ _ _ _ M At)as Map.
assert(Heap:YbwQ YTK s tab).
{ intros v Site;destruct(Ybey start s tab M Base At Aa v Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(YbwU start s v hp M Base At Site Hp)))). }
rewrite(proj1 access_commands)in Prefix;destruct Prefix as(r&v& [= <-] &Reset&b&z& [= <-] &Loop&_& <-).
inversion Reset;subst;match goal with E:evaluate(Assign _ _ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
lazymatch type of Loop with child_run _ ?st _ _=>set(en:=st)in*end.
inversion Loop;subst.
assert(Reach:reached YTK s access_loop en).
{ rewrite(proj1 access_commands);eapply reached_child;[eapply reached_child;[apply reached_root|exact Reset]|apply seq_left_run]. }
lazymatch goal with E:evaluate(access_loop,en)=(None,?u) |- _=>apply(Yd1e _ _ tab m array n Heap(YbwV start s tab M Base At Aa)0 en u Reach Map ltac:(apply Yat;[discriminate|exact Aa])Low Table); [apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact Nl]|apply YaS|apply N.le_0_l|exact Bound|exact E]end.
Qed.
Theorem YlbO {F}(start s u t:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->Ybwj start ->reached QG.entry_call start Y8T s ->Ybdb s m ->Ya s(strlit "m")m ->Ya s(strlit "aa")tab ->follows_route Ybek Y8T s YTK u ->follows_route[seq_second;seq_second]YTK u Ybeq t ->Ya t(strlit "aa")tab/\Yd1Q t tab/\Yl t m 40=Yl s m 40.
Proof.
intros M Base Inputs Site Init Msg Aa Warm Rows.
pose proof(path_mapped _ _ _ _ M Site)as Map.
destruct(Yben start M Base s tab Site Aa)as(base&Ptr&Space).
destruct(Yd1i start s u m base tab M Base Site Map Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&Gas).
pose proof(Ybwg s u tab m base Map Init Aa Ptr Space Warm(Ybwk start s m tab M Base Inputs Site Init Msg Aa))as Array.
destruct Init as(a&ks&ns&ord&A&Low&Rest);unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(YlbN start u t tab m M Base(reached_trans _ _ _ _ _ _ Site(YdD _ _ _ _ _ Warm))Au Low(Yd1S u tab keys nodes order L)Array Rows)as(Af&End&G).
exact(conj Af(conj End(eq_trans G Gas))).
Qed.
End Qdpz.
Module Qdq0.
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
Import QG QJ QQ QaX QbN QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaf.
Import ProtectedGlobal.
Import Qa3C Qak Qdc Qdy Qbg QxU QAU Qb3U.
Definition YlbP:=spine_route Ybdd YemM.
Example message_to_sender_route:unique_route(binding_tail::YlbP)Ybdd Y2C Y8T/\slot_route(strlit "m")YlbP YemM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlbQ {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Y8T s ->exists m,Ya s(strlit "m")m.
Proof.
intros M Site;destruct message_to_sender_route as(U&Frame).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Site)as(en&Origin&q&u& [= <-] &Edge&Tail).
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct(Ymq _ _ _ _ _ _ _ _ en u U C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yal en _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(Ybwl(set_locals ls(dec_clock en))z val C Call)as(m&P& -> &_).
exists m;unfold Ya;lazymatch type of Tail with follows_route _ _ ?st _ _=>rewrite(YnB YlbP Ybdd YemM Y8T(strlit "m")st s(proj2 U)Frame(YfE _ _ _ _ C Edge)Tail);apply YaS end.
Qed.
End Qdq0.
Module Qdq1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QCT QaQ Qaam.
Definition YlbR(p:prog 64):=match p with|Seq(Assign Local _ _) (Seq(While(Cmp Less _(Var Local k))_)_)=>bool_decide(k=strlit "nkeys")|_=>false end.
Lemma YlbS:unique_route[seq_second;binding_tail]YlbR Ybeq Yd20.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdq1.
Module Qdq2.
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
Import QG QJ QQ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc QxU QAG QaGB QaGD Qdpy Qdpz QaaX QCT Qdpx Qdq0.
Example reached_address_rows_route:unique_route[seq_second;seq_second]YlbE YTK Ybeq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YlbT {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybwj start ->reached QG.entry_call start Ybeq s ->exists aa,Ya s(strlit "aa")aa/\Yd1Q s aa.
Proof.
intros M B Arrays Site.
destruct(YeX _ _ _ _ _ _ reached_address_rows_route(proj1 M)Site)as(v&V&Rows).
destruct(YeX _ _ _ _ _ _ Ybwf(proj1 M)V)as(w&W&Warm).
destruct(YlbQ start w M W)as(m&Msg).
pose proof(YlbM start w m M B W Msg)as Init.
destruct Init as(aa&k&n&o&Aa&Room&Data).
assert(Init:Ybdb w m)by(exists aa,k,n,o;auto).
destruct(YlbO start w v s m aa M B Arrays W Init Msg Aa Warm Rows)as(As&Layout&_).
exists aa;auto.
Qed.
End Qdq2.
Module Qdq3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qdr QFG QiP Qae QDu.
Import alignment.
Import Qf0 Qo8 QaaX QaQ QaaV Qaar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qdr QFG QiP Qae QDu.
Import alignment.
Import Qf0 Qo8 QaaX.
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
Import QaP QeQ QU Qay QbM Qao QT QN Qds QeC Qm0 QGO QFy Qhc QGt QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QeC QnC Qeg QaJ Qat QiA.
Import QgR Qa9 Qat QaJ QnC QiA Qcz Qcg QM3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Lemma YlbU {F}(s:state 64 F)tab cap keys nodes order pos next size lanes half:Y71 s tab keys nodes order size(8*lanes)cap pos next ->YbdU s keys nodes order cap ->2<=cap ->0<w2n next<=cap+1 ->w2n next=2*w2n pos ->cap=2*half ->sourceBase<=w2n tab ->YlI size ->1<=lanes ->exists hp r,Yo r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybl s hp r.
Proof.
intros(Fresh&root&live&tag& [Route Link] &Before)(Ak&An&Ao&hp&Hp&Grow&Lim)Min Nx Two ->Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yo:=tab;Yaw:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YL9;unfold Y2z,table_stride,Yde;cbn[Yo Yaw table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
right;exists pos,next;split;[split;[exact Fresh|exists root,live,tag;auto]|split;[lia|exact Two]].
Qed.
Lemma YlbV {F}(s:state 64 F)tab keys nodes order size lanes half:fresh_layout s tab keys nodes order(n2w 0)size(8*lanes) (2*half) (n2w 1) ->YeB s tab ->YbdU s keys nodes order(2*half) ->1<=half ->sourceBase<=w2n tab ->YlI size ->1<=lanes ->exists hp r,Yo r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybl s hp r.
Proof.
intros Fresh Empty(Ak&An&Ao&hp&Hp&Grow&Lim)Min Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yo:=tab;Yaw:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YL9;unfold Y2z,table_stride,Yde;cbn[Yo Yaw table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
left;split;[exact(proj1 Fresh)|split;[exact(proj2 Fresh)|exact Empty]].
Qed.
Definition ready_table {F}(s:state 64 F)tab:=exists hp r,Yo r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybl s hp r.
Lemma YlbW {F}(s:state 64 F)tab:sourceBase<=w2n tab ->Yd1Q s tab ->ready_table s tab.
Proof.
intros Base(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even).
exact(YlbU s tab cap keys nodes order pos next 20 3 half Link Back Min Nx Two Even Base ltac:(unfold YlI;auto)ltac:(lia)).
Qed.
Lemma YlbX {F}(s:state 64 F)tab:sourceBase<=w2n tab ->storage_table_state s tab ->ready_table s tab.
Proof.
intros Base[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even)].
- exact(YlbV s tab keys nodes order 52 7 8 Fresh Empty Back ltac:(lia)Base ltac:(unfold YlI;auto)ltac:(lia)).
- exact(YlbU s tab cap keys nodes order pos next 52 7 half Link Back Min Nx Two Even Base ltac:(unfold YlI;auto)ltac:(lia)).
Qed.
Lemma ready_heap {F}(s:state 64 F)tab:ready_table s tab ->has_heap s.
Proof. intros(hp&r&_&Hp&Lim&_);exists 0,hp;split;[exact Hp|lia]. Qed.
Lemma YlbY {F}(s:state 64 F)tab:sourceBase<=w2n tab ->ready_table s tab ->room s<=251658241.
Proof.
intros Base(hp&r&_&Hp&Lim&Le&_);rewrite(Ytr s hp Hp Lim);unfold sourceBase in Base;change(w2n Yy)with 2952790016 in*;lia.
Qed.
  Definition insertion(name:varname)(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;e;Const(n2w 1)].
Lemma insertion_alive {F}(s:state 64 F)name e tab:mapped s ->Ya s name tab ->ready_table s tab ->Ycl 12 s(insertion name e) (YA(insertion name e)+(YmN+0)).
Proof.
intros M Aa(hp&r&Addr&Hp&Lim&_&Ready).
apply alive_call;[exact M| |reflexivity|intros;discriminate|intros;discriminate].
intros body ls rt(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Local name;e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Aa;rewrite Aa in Args.
destruct(eval s e)as[v|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch goal with|- Ycl _ ?x _ _=>set(en:=x)end.
refine(YkbU 12 en hp r(panSem.Word(n2w 1))ltac:(lia)_(ex_intro _ 0(ex_intro _ hp(conj Hp(conj(N.le_0_l _)Lim))))eq_refl).
split;[exact M|split;[unfold Ya;rewrite Addr;reflexivity|split;[exact Hp|split;[exact Lim|exact(QRV.Yv5 s en hp r eq_refl Ready)]]]].
Qed.
  Theorem YlbZ {F} C g b(I:state 64 F ->N ->Prop)row fail: (forall s n v r u k,I s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YA b(dec_clock s)=Some k ->match r with None|Some panSem.Continue=>k+C*room u<=row+C*room s/\exists m,m<n/\I u m|_=>k<=fail end) ->forall n s r t,I s n ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YA(While g b)s=Some k ->k<=YA(While g b)+(YA(While g b)+row)*n+fail+C*room s.
Proof.
intro Step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t J E Good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:Ck;[injection W as<-;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(Nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA b(dec_clock s))as[j Jw].
pose proof(Step _ _ _ _ _ _ J G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)Ck B Nt Jw)as Next.
rewrite<-YaO,Jw in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct Next as(Paid&m&Less&Inv);destruct(Yaz YA(While g b)u)as[h H];pose proof(IH _ Less u _ _ Inv E Good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdq3.
Module Qdq4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qd0 Qf0 QAG Q8m QCT Q88 QkG QaG9 QaGA Qac Qaac QaaX Qaae QaGB QaGD QaQ Qaam Qaan Qaaq Qaar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qd0 Qf0 QAG Q8m QCT Q88 QkG QaG9 QaGA Qac Qaac QaaX Qaae QaGB QaGD QaQ Qaas Qaam Qaar Qaan Qdpx Qb2v.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qd0 Qf0 QAG Q8m QCT Q88 QkG QaG9 QaGA Qac Qaac QaaX Qaae QaGB QaGD.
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
Import QG QJ QQ QaX QbN QU QN QT Qac Qfd Qaw Qaf.
Import Qae ProtectedGlobal.
Import Qa3C Qdc Q4f Qbg QaZ QaGA QAG Q8m QkG QaGB QaGD Qdpy QaG9 QaaX QCT Qdpx Qdq0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qd0 Qf0 QAG Q8m QCT Q88 QkG QaG9 QaGA QaGB Qac QaGD QaQ QaZ QU.
Import asm.
Import Q4f Qb2v.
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
Import QoN Qat Qa9 QaQ QaM QJ Qab QQ Qac QvP Qh5 Qaf.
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
Import Qsj QlT Qyj Qaw QoN QFF QaW QSB QvG.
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
Import QG QN QQ QaM QcJ QJ Qab QoN Qaw Qac Qsj Q8z QJ3 QDo QvG QtW QeW.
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
Import Qby QaQ QdO QQ QG QN QJ Qaf Qae QaT Qat Qas Qab QU Qac ProtectedGlobal Qaw QT QaM QFu QET Qh5 SiteTracker QbX Qb34 Qr5 QcFS QvP Qmv Qb2v Qb3E QoN QbY QcGk QcGm QcGl QRa QAi QS7 QcI2 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QbW QbN QhI QfS QWx QiZ Qbg Qs9 Qay Qao QaP.
Import QcGe QaX QWA Q4f QPM Qb1J Qcl Qcn QcR QrC Qfd QaN QdOq QdOr QdOt QaW Qj2 QdOu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qd0 Qf0 QAG Q8m QCT Q88 QkG QaG9 QaGA Qac Qaac QaaX Qaae QaGB QaGD QaQ Qaam Qaan Qaaq Qaar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB QaW QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qd0 Qf0 QAG Q8m QCT Q88 QkG QaG9 QaGA Qac Qaac QaaX Qaae QaGB QaGD.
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
Import QaP QeQ QU Qay QbM Qao QT QN QaN Qa8 Qds QeC Qm0 QGO QFy Qhc QGt Qbn QQ Qfo Qcz Qcg Qvu QJ.
Import alist.
Import Qhf.
Import QpU QeC QnC Qat QiA.
Import Qbn Qa9 Qat QnC QiA Qcz Qcg QM3 Qdq1 Qdq2 Qaac Qaar Qaas Qaan QCT Qa8 Qao QdOr QbY6 QcGe Qdpt Qdq3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Example loops_same:QdOu.warm_loop=access_loop/\QdOu.Ykps=storage_loop/\QdOu.Ykpt QdOu.warm_mark QdOu.warm_loop=YTK/\QdOu.Ykpt QdOu.Ykpn QdOu.Ykps=Yd20.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example bodies_same:Ybep=Seq(insertion(strlit "aa")access_key)Ybdh/\Yd23=Seq(insertion(strlit "ak")Yu9)Ybdh.
Proof. vm_compute;split;reflexivity. Qed.
Definition round_fee:N:=60800.
Example keys_small:YA(insertion(strlit "aa")access_key)<=60/\YA(insertion(strlit "ak")Yu9)<=60.
Proof. vm_compute;split;discriminate. Qed.
Lemma Ylba {F}:@Yb1 F YA Ybdh 20.
Proof.
assert(Q:exists n,Yda(fun _=>None)Ybdh=Some n/\n<=20)by(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]).
destruct Q as(n&Q&Le);intros z r t k Mz E Nt W.
pose proof(YdY(fun _=>None)ltac:(intros f ps p sh m _ X;discriminate X)Ybdh n Q z r t k Mz E Nt W);lia.
Qed.
Lemma Ylbb {F}(s:state 64 F)name e tab:YA(insertion name e)<=60 ->mapped s ->Ya s name tab ->ready_table s tab ->Ycl 12 s(Seq(insertion name e)Ybdh)round_fee.
Proof.
intros Small M Aa Ready.
refine(YiT 12 s _ _ _(YiA 12 s _ _ _ 20(insertion_alive s name e tab M Aa Ready)_)_).
- intros u E Hu;pose proof(YI _ _ _ _ E M)as Mu;exact(YoA 12 u Ybdh 20 eq_refl Mu Hu(fun r t k=>Ylba u r t k Mu)).
- unfold round_fee,YmN;lia.
Qed.
Lemma below_count {F}(s:state 64 F)e j(n w:word 64):Ya s Ywy(n2w j) ->eval s e=Some(ValWord n) ->j<=w2n n ->eval s(Cmp Less(Var Local Ywy)e)=Some(ValWord w) ->w<>n2w 0 ->j<w2n n.
Proof.
intros I N0 J G Nz;destruct(N.eq_dec j(w2n n))as[->|Ne];[|lia];exfalso.
rewrite n2w_w2n in I;cbn[eval]in G;unfold Ya in I;rewrite I,N0 in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;contradiction.
Qed.
  Theorem Ylbc {F} m i g b rest(start u s:state 64 F)q:Ykpk m i(While g b)rest ->panSem.code start=Yi ->reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x/\ evaluate(Assign Local i(panLang.Const(n2w 0)),x)=(None,s).
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(Ykpl m u s q _ D(YN _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc7 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(YkM _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst;pose proof Run as Keep.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists x;split;[exact Rx|split;[reflexivity|exact Keep]].
Qed.
Lemma same_word {F}(s:state 64 F)k(a b:word 64):Ya s k a ->Ya s k b ->a=b.
Proof. unfold Ya;intros A B;rewrite A in B;exact(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>a end)B). Qed.
Section Warm.
Context(start:state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Definition Ylbd(s:St)(n:N):=exists(v:St)tab array c j,reached QG.entry_call start YTK v/\Ya v(strlit "aa")tab/\ reached YTK v access_loop s/\mapped s/\Ya s(strlit "aa")tab/\Yd1Q s tab/\Ya s(strlit "al_addrs")array/\ Ya s(strlit "nal")c/\Ya s Ywy(n2w j) /\j<=w2n(c+n2w 1)%w/\YQo s tab array(w2n(c+n2w 1)%w) /\n=w2n(c+n2w 1)%w-j.
Lemma Ylbe(v:St)tab:reached QG.entry_call start YTK v ->Ya v(strlit "aa")tab ->YbwQ YTK v tab.
Proof.
intros At Aa t Site;destruct(Ybey start v tab M Base At Aa t Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(YbwU start v t hp M Base At Site Hp)))).
Qed.
Lemma Ylbf(s u:St)n w:Ylbd s n ->eval s Ybeo=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Ybep,dec_clock s)=(None,u) ->exists m,m<n/\Ylbd u m.
Proof.
intros(v&tab&array&c&j&At&Av&Path&Ms&Aa&Layout&A&Nl&I&J&Bound& ->)G Nz Tick Iter.
assert(Lt:j<w2n(c+n2w 1)%w)by exact(below_count s _ j _ w I(Ybj s _ _ _ Nl)J G Nz).
pose proof(YbwV start v tab M Base At Av)as Low.
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Body.
assert(Room:w2n(n2w 0:word 64)+176<=w2n tab)by(unfold sourceBase in Low;change(w2n(n2w 0:word 64))with 0;lia).
destruct(Yd1d YTK v(dec_clock s)u tab(n2w 0)array _ j(Ylbe v tab At Av)Low Body Ms Aa Room Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&_).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
exists(w2n(c+n2w 1)%w-(j+1));split;[lia|].
exists v,tab,array,c,(j+1);split;[exact At|split;[exact Av|split;[exact Next|split;[exact(YI _ _ _ _ Iter Ms)|split;[exact Au|split;[exact Lu|]]]]]].
split;[unfold Ya;rewrite(QaN.Ybg(strlit "al_addrs")Ybep eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaN.Ybg(strlit "nal")Ybep eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact Iu|split;[lia|split;[exact Bu|reflexivity]]].
Qed.
Hypothesis Arrays:Ybwj start.
Hypothesis Counts:Qdpt.row_counts start.
Lemma Ylbg(x:St):reached QG.entry_call start YTK x ->evaluate(Assign Local(strlit "i")(panLang.Const(n2w 0)),x)=(None,set_var(strlit "i")(ValWord(n2w 0))x) ->exists n,n<=Qdpt.address_limit+1/\Ylbd(set_var(strlit "i")(ValWord(n2w 0))x)n.
Proof.
intros V Reset.
destruct(Qdpt.warm_count start Counts x ltac:(rewrite(proj1(proj2(proj2 loops_same)));exact V))as(c&Nl&Le).
destruct(YeX _ _ _ _ _ _ Ybwf(proj1 M)V)as(w&W&Warm).
pose proof(path_mapped _ _ _ _ M W)as Mw;pose proof(path_mapped _ _ _ _ M V)as Mx.
destruct(YlbQ start w M W)as(m&Msg).
pose proof(YlbM start w m M Base W Msg)as Init.
pose proof Init as(tab&k0&n0&o0&Aa&Low&_).
destruct(Yben start M Base w tab W Aa)as(base&Ptr&Space).
destruct(Yd1i start w x m base tab M Base W Mw Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&_).
pose proof(Ybwg w x tab m base Mw Init Aa Ptr Space Warm(Ybwk start w m tab M Base Arrays W Init Msg Aa))as(array&c' &A&Nl' &Bound).
assert(c'=n2w c)by(unfold Ya in Nl,Nl';rewrite Nl in Nl';injection Nl' as<-;reflexivity);subst c'.
set(s:=set_var(strlit "i")(ValWord(n2w 0))x).
assert(Cnt:w2n(n2w c+n2w 1:word 64)%w<=Qdpt.address_limit+1).
{ rewrite word_add_n2w,w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|lia]. }
exists(w2n(n2w c+n2w 1:word 64)%w-0);split;[lia|].
exists x,tab,array,(n2w c),0;split;[exact V|split;[exact Au|split]].
- pose proof(proj1 access_commands)as Shape;rewrite Shape.
eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run _ _ x s)]|apply seq_left_run].
exact Reset.
- split;[exact Mx|split;[unfold s;apply Yat;[discriminate|exact Au]|split;[exact(Yd1S x tab keys nodes order L)|]]].
split;[unfold s;apply Yat;[discriminate|exact A]|split;[unfold s;apply Yat;[discriminate|exact Nl]|split;[apply YaS|split;[lia|split;[exact Bound|reflexivity]]]]].
Qed.
Lemma Ylbh(s:St):reached QG.entry_call start access_loop s ->exists n,n<=Qdpt.address_limit+1/\Ylbd s n.
Proof.
refine(YkpE QG.entry_call start Ybeo Ybep(fun s=>exists n,n<=Qdpt.address_limit+1/\Ylbd s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Ylbc _ _ _ _ _ start u x q Ykpu(proj1 M)R E No ltac:(vm_compute;discriminate))as(y&Ry& -> &Reset).
change(reached QG.entry_call start(QdOu.Ykpt QdOu.warm_mark QdOu.warm_loop)y)in Ry.
rewrite(proj1(proj2(proj2 loops_same)))in Ry;exact(Ylbg y Ry Reset).
- intros x w t r _(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfU _(proj2(proj2 access_commands))_ _ _ Run)]);subst r.
destruct(Ylbf x t n w I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
  Definition warm_total:=YA access_loop+(YA access_loop+round_fee)*(Qdpt.address_limit+1)+12*251658241.
Theorem Ylbi fail:YbZ QG.entry_call start Ybep fail ->YbZ QG.entry_call start access_loop(warm_total+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(Ylbh s R)as(n&Le&I).
set(inv:=fun x m=>Ylbd x m/\reached QG.entry_call start access_loop x).
assert(Bound:k<=YA access_loop+(YA access_loop+round_fee)*n+fail+12*room s).
{ refine(YlbZ 12 Ybeo Ybep inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(v&tab&array&c&j&At&Av&Path&Mx&Aa&Layout&_).
pose proof(YbwV start v tab M Base At Av)as Low.
pose proof(YfU _(proj2(proj2 access_commands))_ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:Ycl 12(dec_clock x)Ybep round_fee).
{ rewrite(proj1 bodies_same);exact(Ylbb(dec_clock x) (strlit "aa")access_key tab(proj1 keys_small)Mx Aa(YlbW(dec_clock x)tab Low Layout)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(Ylbf x u m w Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(v&tab&array&c&j&At&Av&_&_&_&Layout&_).
pose proof(YbwV start v tab M Base At Av)as Low.
pose proof(YlbY s tab Low(YlbW s tab Low Layout))as Rs.
unfold warm_total;nia.
Qed.
  Hypothesis Keys:Yel0 start.
Definition slot_state(s:St)(n:N):=exists tab array c j,sourceBase<=w2n tab/\(0<w2n c ->w2n array+52*w2n c+7<=w2n tab) /\mapped s/\Ya s(strlit "ak")tab/\storage_table_state s tab/\ Ya s(strlit "al_keys")array/\Ya s(strlit "nkeys")c/\Ya s Ywy(n2w j) /\j<=w2n c/\n=w2n c-j.
Lemma Ylbj:ordinary_with_bytes Yd23=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_next(s u:St)n w:reached QG.entry_call start storage_loop s ->slot_state s n ->eval s storage_guard=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Yd23,dec_clock s)=(None,u) ->exists m,m<n/\slot_state u m.
Proof.
intros Site(tab&array&c&j&Low&Bound&Ms&Ak&Table&A&Nl&I&J& ->)G Nz Tick Iter.
assert(Lt:j<w2n c)by exact(below_count s(Var Local(strlit "nkeys"))j c w I Nl J G Nz).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd2B start(dec_clock s)u tab array(w2n c)j M Base At Ms Ak Low Table A I Lt(Bound ltac:(lia))Iter)as(AkU&IU&Layout&_).
exists(w2n c-(j+1));split;[lia|].
exists tab,array,c,(j+1);split;[exact Low|split;[exact Bound|split;[exact(YI _ _ _ _ Iter Ms)|split;[exact AkU|split;[right;exact Layout|]]]]].
split;[unfold Ya;rewrite(QaN.Ybg(strlit "al_keys")Yd23 eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaN.Ybg(strlit "nkeys")Yd23 eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact IU|split;[lia|reflexivity]].
Qed.
Lemma Ylbk(u:St):reached QG.entry_call start Yd20 u ->exists n,n<=Qdpt.slot_room/\slot_state(set_var(strlit "i")(ValWord(n2w 0))u)n.
Proof.
intros U.
destruct(Qdpt.slots_count start Counts u ltac:(rewrite(proj2(proj2(proj2 loops_same)));exact U))as(c&Nl&Le).
destruct(YeX _ _ _ _ _ _ YlbS(proj1 M)U)as(s&Site&Construct).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ M U)as Mu;pose proof(proj1 Ms)as C.
destruct(YlbT start s M Base Arrays Site)as(aa&Aa&Table).
destruct(YeX _ _ _ _ _ _ YlbI(proj1 M)Site)as(fields&At&Prefix).
destruct(Yel1 start fields M Base Keys At)as(keys&k&stop&Key&Nk&Limit&Hp&Room).
assert(Cast:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
destruct(YlbK fields s keys(n2w k)stop(path_mapped _ _ _ _ M At)Hp ltac:(rewrite Cast;exact Room)Key Nk Prefix)as(Ks&Ns&storage&H&Bound).
destruct(Yd29 start s Ybeq M Base eq_refl Site)as(tab&Ht&Low&Top&Al).
assert(tab=storage)by(unfold Yn in H;rewrite Ht in H;injection H as<-;reflexivity);subst tab.
destruct(Yd22 s u aa storage Ms Ht Low Top Al Table Aa Construct)as(_&Ak&an&ao&ac&sk&sn&so&Fresh&Empty&Back&_).
assert(Ku:Ya u(strlit "al_keys")keys)by(unfold Ya;rewrite(YnB _ _ _ _(strlit "al_keys")s u YlbS eq_refl C Construct);exact Ks).
assert(Nu:Ya u(strlit "nkeys")(n2w k))by(unfold Ya;rewrite(YnB _ _ _ _(strlit "nkeys")s u YlbS eq_refl C Construct);exact Ns).
assert(Eq:(n2w k:word 64)=n2w c)by exact(same_word u _ _ _ Nu Nl).
exists(w2n(n2w k:word 64)-0);split;[rewrite Eq,w2n_n2w,N.sub_0_r;eapply N.le_trans;[apply N.Div0.mod_le|exact Le]|].
exists storage,keys,(n2w k),0;split;[exact Low|split;[intros _;lia|split;[exact Mu|split;[apply Yat;[discriminate|exact Ak]|split;[left;exists sk,sn,so;exact(conj Fresh(conj Empty Back))|]]]]].
split;[apply Yat;[discriminate|exact Ku]|split;[apply Yat;[discriminate|exact Nu]|split;[apply YaS|split;[lia|reflexivity]]]].
Qed.
Lemma Ylbl(s:St):reached QG.entry_call start storage_loop s ->exists n,n<=Qdpt.slot_room/\slot_state s n.
Proof.
refine(YkpE QG.entry_call start storage_guard Yd23(fun s=>exists n,n<=Qdpt.slot_room/\slot_state s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Qdpt.slots_entry start M q u x R E No)as(_&y&Ry& ->).
rewrite(proj2(proj2(proj2 loops_same)))in Ry;exact(Ylbk y Ry).
- intros x w t r Rx(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfU _ Ylbj _ _ _ Run)]);subst r.
destruct(slot_next x t n w Rx I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
Definition Ylbm:=YA storage_loop+(YA storage_loop+round_fee)*Qdpt.slot_room+12*251658241.
Theorem Ylbn fail:YbZ QG.entry_call start Yd23 fail ->YbZ QG.entry_call start storage_loop(Ylbm+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(Ylbl s R)as(n&Le&I).
set(inv:=fun x m=>slot_state x m/\reached QG.entry_call start storage_loop x).
assert(Bound:k<=YA storage_loop+(YA storage_loop+round_fee)*n+fail+12*room s).
{ refine(YlbZ 12 storage_guard Yd23 inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(tab&array&c&j&Low&_&Mx&Ak&Table&_).
pose proof(YfU _ Ylbj _ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:Ycl 12(dec_clock x)Yd23 round_fee).
{ rewrite(proj2 bodies_same);exact(Ylbb(dec_clock x) (strlit "ak")Yu9 tab(proj2 keys_small)Mx Ak(YlbX(dec_clock x)tab Low Table)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(slot_next x u m w Rx Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(tab&array&c&j&Low&_&_&_&Table&_).
pose proof(YlbY s tab Low(YlbX s tab Low Table))as Rs.
unfold Ylbm;nia.
Qed.
End Warm.
  Theorem Ylbo:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Ybwj start/\Yel0 start).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn YkpB))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yaa _ _ _ D)as B.
cbv zeta;set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start YoR u ->Yn u array ->YhnI u array).
{ intros u array Ru Hp;apply(YkpC 2 start u array);refine(Rows0(Ycw 2 u)array(Yg3 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
apply(YgPC start M B).
- intros u array Ru Hp;destruct(Rows u array Ru Hp)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
exists n,be,key;repeat(split;[assumption|]);intro Pos;destruct(Data Pos)as(tx&records&Tx&In&_);exists tx,records;auto.
- intros u tx n Ru Tx Nal Pos Small.
destruct(Ybxk start u YoR M B eq_refl Ru)as(array&H&_).
destruct(Rows u array Ru H)as(n' &be&key&Nal' &Small' &_&_&_&_&Data).
assert(n'=n)by(pose proof(f_equal w2n(same_word u _ _ _ Nal' Nal))as Eq;change(dimword 64)with 18446744073709551616 in*;rewrite !w2n_n2w,!N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);exact Eq);subst n'.
destruct(Data Pos)as(tx' &records&Tx' &_&Field&Wide).
assert(tx'=tx)by(unfold Ya in Tx,Tx';rewrite Tx in Tx';injection Tx' as<-;reflexivity);subst tx'.
exact(conj Wide Field).
Qed.
Definition Ylbp:N:=Eval vm_compute in warm_total.
Definition Ylbq:N:=Eval vm_compute in Ylbm.
Example totals:warm_total=Ylbp/\Ylbm=Ylbq.
Proof. vm_compute;split;reflexivity. Qed.
Example rows_same:QdOu.warm_body=Ybep/\QdOu.Ykpr=Yd23.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Ylbr:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall row, (YbZ QG.entry_call start QdOu.warm_body row ->YbZ QG.entry_call start QdOu.warm_loop(Ylbp+row)) /\ (YbZ QG.entry_call start QdOu.Ykpr row ->YbZ QG.entry_call start QdOu.Ykps(Ylbq+row))).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ Qdpt.covered_row_counts Ylbo)))).
intros input ctxt s0 k(D&Facts&Counts&Arrays&Keys);cbv zeta in*.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yaa _ _ _ D)as B.
intro row;rewrite(proj1 rows_same),(proj2 rows_same),(proj1 loops_same),(proj1(proj2 loops_same)),<-(proj1 totals),<-(proj2 totals).
split;intro Row;[exact(Ylbi _ M B Arrays Counts row Row)|exact(Ylbn _ M B Arrays Counts Keys row Row)].
Qed.
End Qdq4.
Module Qdq5.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgw QTw QQK QvO QaQ Qae Qad QQ Qaa QaO QaK QZ QT QN Qbg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Ylbs {F}(s:state 64 F)l(P:footprint)n cap:=exists hp data,Yn s hp/\YeR s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\ w2n data+8*cap<=w2n hp<=w2n Yy/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\ (w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem Ylbt {F}(s z t:state 64 F)l P n cap key e rv value:mapped s ->Ylbs s l P n cap ->evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->Ylbs t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcNj s l P).
{ apply(YdUk s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye9I(YN1 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdUl s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbT writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yac hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt(if n<?cap then hp else Yac hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yac hp(n2w(8*cap*2))),base;split.
+unfold Yn;rewrite(proj2(Ybr _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold YeR,Yl in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End Qdq5.
Module Qdq6.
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
Import QN QT QU QZ Qa1 Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qay Qao QbM.
Local Opaque source_work.
Theorem Ylbu {F}(s t:state 64 F)l data n cap esz rv:Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->Yl s l 0=panSem.Word data ->Yl s l 8=panSem.Word n ->Yl s l 16=panSem.Word cap ->w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->forall k,source_work YA(Yh guestFn_lst_push)s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite YaO in W.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsQ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsQ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold Yh,guestFn_lst_push in W;cbn[work_layer panLang.body]in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn[evaluate_body eval]in W;rewrite Ne,Ce in W;cbn[ValWord word_cmp]in W;rewrite Low in W.
rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
rewrite Ne in W;cbn[ValWord]in W;rewrite Low in W;cbn[negb ValWord]in W.
repeat rewrite(proj2(bool_decide_spec _)eq_refl)in W.
cbn[negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as<-;vm_compute;discriminate.
Qed.
End Qdq6.
Module Qdq7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QS9 Qe0 QJ SiteTracker QG QQ QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaQ QbY Qdc QgI QaM Qab QY6.
Import QTU QvO.
Import QaL QcO QaC Quu QaZ Qdd QRB Qdq5 Qdq6 Qay Qao QbM.
Local Opaque source_work.
Lemma Ylbv {F}(s t:state 64 F)bo l(P:footprint)n cap k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->Ylbs s l P n cap ->evaluate(Yxs,s)=(None,t) ->source_work YA Yxs s=Some k ->n<cap ->k<=1200.
Proof.
intros M Bo(Dom&Ptr)Live Run W Small.
pose proof(YHU _ _ _ _ _ _ _ Run)as Tick.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y37 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yvb _ _ _ _ Store)as(v&Val).
destruct(YgT _ _ _ Val)as[w ->].
destruct(YdUA false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YOd s _ _ _(YdQ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybc(strlit "bo")(YUs false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite YaO in W;unfold Yxs in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp&data&H& (B&Len&K) &Pos&Size&Head& (End&Lim) &_).
assert(Fit:cap<dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(Yaz YA(Yh guestFn_lst_push)(YN1 s l))as(j&J).
pose proof(Ylbu(YN1 s l)z l data(n2w n)(n2w cap)(n2w 8)rv eq_refl eq_refl B Len K ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia)Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold Yix,Yn4,QbA.YyZ in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(Yaz YA p st)as[h A];rewrite A in W;rewrite YaO in A;cbn[work_layer]in A;lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold Yix,Yn4,QbA.YyZ in A;cbn[option_map]in A;apply same in A;rewrite<-A in W;unfold Yix,Yn4,QbA.YyZ in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End Qdq7.
Module Qdq8.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QG QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaQ QbY Qdc QgI QaM Qab QY6.
Import QTU.
Import QaL QcO QaC Quu QaZ Qdd QbC QRB Qdq5.
Theorem Ylbw {F}(s t:state 64 F)bo l(P:footprint)n cap:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->Ylbs s l P n cap ->evaluate(Yxs,s)=(None,t) ->Ylbs t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y37 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yvb _ _ _ _ Store)as(v&Val).
destruct(YgT _ _ _ Val)as[w ->].
destruct(YdUA false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YOd s _ _ _(YdQ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybc(strlit "bo")(YUs false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(Ylbt s z mid l P n cap(YKE false)(YdU1 false)rv w M Live Call Val Store)as After.
destruct(Yc5 _ _ _ _ Step)as(value&_& ->);exact After.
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
Import QaP QeQ Qay QbM Qao QT QN Qbn Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qrl QcJq QdJY QdOs Qwb Qdpw QRB Qa8.
Definition Ylbx:N:=Eval vm_compute in match Yda YkZy Yxs with Some k=>k|None=>0 end.
Print Ylbx.
Lemma Ylby F:@Yb1 F YA Yxs Ylbx.
Proof. exact(YdY _(sharp_sound F)Yxs Ylbx ltac:(vm_compute;reflexivity)). Qed.
End Qdq9.
Module QdqA.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QQ QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ QgG Qag QaQ QbY Qdc QgI QaM Qab QY6.
Import QaL QRB QNW Qdq5 Qay Qao QbM.
Local Opaque source_work.
Import Qdq7 Qdq8 Qdq9 QdKU Qlv.
Definition Ylbz n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition Ylc0:N:=250000000000000.
Lemma vector_cap {F}(s:state 64 F)l P n c:Ylbs s l P n c ->0<c/\n<=c/\c<400000000/\N.log2 c<64.
Proof.
intros(h&data&_&_&Pos&Size&_&End&_).
change(w2n Yy)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem Ylc1 {F}(s t:state 64 F)bo l(P:footprint)r k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YEh s l P ->evaluate(Yuf,s)=(r,t) ->r<>Some TimeOut ->source_work YA Yuf s=Some k ->k<=Ylc0.
Proof.
intros M Bo Cell Slot(hp&data&n&c&V)Run NT W.
set(I:=fun(u:state 64 F)(v:N)=>exists i d,mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 l/\Ylbs u l P i d/\v=Ylbz i d).
assert(Init:I s(Ylbz n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold Yuf in Run,W.
enough(B:k<=4+Ylbx+Ylbz n c)by(unfold Ylc0,Ylbx,Ylbz in*;lia).
refine(Ykbu YA _ Yxs I Ylbx _(Ylbz n c)s r t Init Run NT k W).
intros x m v out z(i&d&Mx&Bx&S&Live& ->)G NZ Tick E Good j J.
pose proof(Ylby F(dec_clock x)_ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(YD6 Yxs eq_refl _ _ E)|].
destruct(Ylbw(dec_clock x)z bo l P i d Mx Bx S Live E)as(New&Kept).
exists(Ylbz(i+1) (if i<?d then d else 2*d)).
assert(Next:I z(Ylbz(i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(YI _ _ _ _ E Mx)|split].
- rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")Yoq Yxs=true)_ _ E);exact Bx.
- split;[split|split].
+rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+unfold Yl;rewrite Kept by exact Cell;exact(proj2 S).
+exact New.
+reflexivity. }
change(YA(While(panLang.Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "nl")))Yxs))with 4.
destruct(vector_cap _ _ _ _ _ Live)as(Pos&Le&Top&Bits).
split;[|split;[exact Next|]].
all:unfold Ylbz,Ylbx in*;destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(Ylbv(dec_clock x)z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End QdqA.
Module QdqB.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5 Qaf.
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
Import Qsj QlT Qyj QFF QaW QSB QvG.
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
Import QG QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QG QJ Qaf QaT Qat Qas Qab QU ProtectedGlobal QT QaM QFu Qdk QET Qh5 SiteTracker QbX Qr5 QvP Qmv Qb3E QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QbW QhI QfS QWx QiZ Qbg Qs9 QaP.
Import QaX QWA QbYE Q4f Q4w QPM Qb1J QWQ Q29 QdOq QdOr QdOt QaW QcT Qj2 QdOu.
Open Scope N_scope.
Import Qdpt Q9G Q4w QdPb.
Definition Ylc2(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") &&bool_decide(n=strlit "nal")|_=>false end.
Definition Ylc3:=Seq YXl YwB.
Definition Ylc4:=Dec(strlit "i")One(panLang.Const(n2w 0))Ylc3.
Lemma Ylc5: (forallb(Yrq Ylc2 Ymx)(functions guestAst)=true/\Ye1(YjT Ylc2)QG.entry_call=[Ylc3;YXl]) /\ Yq5(heads Ylc2)Ylc4/\Ylc2 YXl=true/\Ye1 Ylc2 QG.entry_call=[YXl].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylc6:Ykpf(heads Ylc2)Ylc3 YFu YoR/\ spine_slot(heads Ylc2) (strlit "nal")Y06=true/\heads Ylc2 YoR=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma Ylc7 q u s:reached QG.entry_call start q u ->child_run q u YXl s ->q<>YXl ->Ya s(strlit "i") (n2w 0) /\exists n,Ya s(strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct Ylc5 as((D&Only) &Par&Hit&_).
pose proof(Ykpl Ylc2 u s q _ D(YN _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc7 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold Ylc3 in Edge;inversion Edge;subst;reflexivity).
destruct Ylc6 as(A&B&C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(YkM _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
unfold Ylc4 in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;apply YaS.
Qed.
Theorem Ylc8 row:YbZ QG.entry_call start YKY row ->YbZ QG.entry_call start YXl(scan_cost(below(strlit "i")Ykpp)YKY row address_limit).
Proof.
change YXl with(While(below(strlit "i")Ykpp)YKY).
apply YkpF;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yceh(strlit "nal")YKY st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(Ylc7 q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End QdqB.
Module QdqC.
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
Import QN QT QU QQ QaQ QaK Qaa QiF Qef Qbg QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qha Qam Qdd QaZ QbC Qfj QVH Qbn Qao Qa8.
Definition dst:=YdK3(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):evaluate(YdK4,s)=(None,t) ->exists data i,Ya s(strlit "stable_lp")data/\ Ya s(strlit "i")(n2w i).
Proof.
unfold YdK4;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(YdK3(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold YdK3 in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qlv QaW QG.
Definition remaining {F}(s:state 64 F):N:=match eval s dst with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(YdK6,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(Ya5 _ _ _ _ Run)as(u&Put&Step).
destruct(destination _ _ Put)as(data&i&D&I).
destruct(Yvb _ _ _ _ Put)as(v&V);destruct(YgT _ _ _ V)as[w ->].
destruct(YbT _ _ _ _ _ _(YdK9 s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YDy in Domain as(_&Limit).
destruct(Yc5 _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybr _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybj _ _ _ _ Iu)in A;injection A as<-.
unfold remaining,dst;rewrite(YdK9 s _ data i D I).
erewrite(YdK9 _ _ data(i+1)).
- replace((i+1)*8)with(i*8+8)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn[ValWord]. rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D].
- rewrite<-word_add_n2w;apply YaS.
Qed.
Definition row_fee:=Eval vm_compute in match Yda(fun _=>None)YdK6 with Some n=>n|None=>0 end.
Lemma Ylc9 {F}:@Yb1 F YA YdK6 row_fee.
Proof. apply(YdY(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition YlcA:N:=YA YdK7+(YA YdK7+row_fee)*33806089705.
Lemma YlcB {F}:@Yb1 F YA YdK7 YlcA.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold YdK7 in Run,W.
refine(N.le_trans _ _ _(Yos YA _ YdK6(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Ylc9(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YD6 YdK6 eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YI _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition YlcC(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(Store _ _)_)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:Ye1 YlcC QG.entry_call=[YdK7].
Proof. vm_compute;reflexivity. Qed.
Print YlcA.
End QdqC.
Module QdqD.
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
Import Qsj QlT Qyj QFF QaW QSB QvG.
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
Import QG QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QG QJ QaT Qat Qas Qab ProtectedGlobal QT QaM QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv Qb3E QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ Qs9 Qao QaP.
Import QaX QWA Q4w QPM Qb1J QaW Qj2 QdOq QdOu QdOv QdOt QdOy QFv Q8S Qcg QdOx QdPO QjS Qfl QbY Qa8 QdPb Qdpt Qdpw.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")Ykpp)Y1E copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in Qdq4.Ylbp+warm_row.
Definition slots_price:N:=Eval vm_compute in Qdq4.Ylbq+Yksw.
Print warm_price.
Print slots_price.
Import QdqA QRB Qbn Qao QJ QdqB Q4w.
Definition YlcD:=Eval vm_compute in match Yda(fun _=>None)YKY with Some n=>n|None=>0 end.
Lemma YlcE:Yda(fun _=>None)YKY=Some YlcD.
Proof. vm_compute;reflexivity. Qed.
Lemma YlcF {F}:@Yb1 F YA YKY YlcD.
Proof. apply(YdY(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact YlcE]. Qed.
Definition YlcG:=Eval vm_compute in scan_cost(below(strlit "i")Ykpp)YKY YlcD address_limit.
Import QdqC.
Definition tx_loops:=[(YlcC,YlcA);(Ylc2,YlcG);(copy_mark,Qdpu.Ylb6);(inner_mark,Ykpa);(Ykq4,Yksx);(warm_mark,warm_price);(Ykpn,slots_price);(log_mark,Ylc0);(Ykq6,Yksy)].
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Yjj Ysn message_rows row_table row_price YJX Ye1 tx_loops copy_price warm_price slots_price Yksx Yksy.
Theorem tx_loops_ok(Warm:forall row, (YbZ QG.entry_call start QdOu.warm_body row ->YbZ QG.entry_call start QdOu.warm_loop(Qdq4.Ylbp+row)) /\ (YbZ QG.entry_call start QdOu.Ykpr row ->YbZ QG.entry_call start QdOu.Ykps(Qdq4.Ylbq+row))):row_counts start ->YkqE start Ykss ->List.Forall(YaW QG.entry_call start)Ysn ->YbZ QG.entry_call start Yuf Ylc0 ->Ykre QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(YBK QG.entry_call start Ysn G)as E.
destruct Ykt4 as(R1&R2&R3&R4&R5);destruct Ykt5 as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:Ykre QG.entry_call start Yksv).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(YktF start _ _ _(proj1 M)S1(Ydr _ _ _ _(Ykpd _))). }
assert(Empty:Ykre QG.entry_call start[])by apply List.Forall_nil.
pose proof(YUx QG.entry_call start Yksv _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YUx QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)stable_origin(Ydr _ _ _ _ YlcB))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M) (proj2(proj2(proj2 Ylc5))) (Ylc8 start M Counts _(Ydr _ _ _ _ YlcF)))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S3(Qdpv.YlbB start M Counts))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S1(Ydr _ _ _ _(Ykpd _)))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S6(YkqD start M _ B4))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S4(proj1(Warm warm_row)B2))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S5(proj2(Warm Yksw)B3))|].
apply List.Forall_cons;[exact(YktF start _ _ _(proj1 M)S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(YktF start _ _ _(proj1 M)S7(YkqF start M Ykss _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End QdqD.
Module QdqE.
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
Import Qay QgG Qdc QPM QaP QaX QWA QbY QET QOD QhA Qkb QzZ QaH Qap QfF Qqh QaL Qa9 QvP Qh5 QyK QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QSQ QqH QGs QH1 QEL QEQ Q7Z Qas5 QaQ QiF Qef Qnj Qha QgV Qaem Qow QhI Qdx QbBh QahY Qagw ProtectedGlobal Qcs7 QZ Qag Qan QbF Qac QbR Qau Qae Q7A QcmW QcmU QaT QlS Qas Qat Qhl Qnu Qccb Qab Q1K QbN Qbs QPZ Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE Q82 Qcmc QkC Qcrn QUM Qcro Qd0q.
Import QN QT QG QQ QJ Qai QaM Qav Qa5 Qkx QGc Q7S Qcqz.
Import Basic HostMemory.
Import Qfl IRBackCapBuilderShift.
Import QdOz QdP0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qcrl Qat.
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
Import QZ QT Qag Qan QQ QbF Qac Qai QJ QbR Qnu QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qkx QaM QcmW QcmU QaT QlS Qas Qat Qhl Qnu Qccb Qab Q1K Qav QbN Qbs QPZ.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE QcrC Qcrm Q82 QRB Qcmc QaM QkC.
Import Q2Y Qcr9 QcrE Qcrn QYx Qat.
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
Import QZ QT Qag Qan QQ QbF Qac Qai QJ QbR Qnu QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qkx QcmW QcmU QaT QlS Qas Qat Qhl Qnu Qccb Q1K Qwr QaQ Qbs QaL.
Import Q92 Qcqk QPa QchU QOJ Qby Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp.
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA Qab Qav QPZ QRB QUl QYx Q0x Qe0 QaM QkC Q1R QNW Qcmh Qdc QcrC QcrD.
Import QdPX QdPY Qkx QdPE QdP0.
Import Qcrl.
  Import Q3E QcrE Q2f QRB QNW Qay QbM Q1R Qlv.
Local Opaque source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyY bo rcs j).
Local Abbreviation Inv0:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation YhV:=(YhV bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKy O item bs arr tx msg YhV.
Hypothesis Facts:YjEJ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside YhV a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside YhV a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YEh s l P ->reached Yuf s q u ->YTj q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yan u bo 40 l/\YEh u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Yuf in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya3 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YTj outside_transaction q1=true).
{ unfold Yxs in E1;inversion E1;subst;[eapply YeI;[exact Closed|exact(proj1 M:code(dec_clock s)=Yi)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaR _ _ Closed _ _ _ _(YfE _ _ _ _(proj1 M:code(dec_clock s)=Yi)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(Yxs,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;destruct(YfDv(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);refine(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M)_ _ New Next eq_refl); [rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yoq Yxs=true)_ _ Run);exact Bo0|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yl in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(Yxs,_)=(Some panSem.Continue,_) |- _=>exact(YD6 Yxs eq_refl _ _ H)end.
Qed.
Lemma YlcH z hp u:Inv0 z ->reached Yb9 caller receipt_rows z ->Yn z hp ->reached receipt_rows z Yxs u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YEh u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_&No).
destruct(Ya3 _ _ _ _ Inside)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(YaR _ _(proj1 raw_push_closed)_ _ _ _(YfE _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Ydo z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb9 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjDU Yb9 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,YhV b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydo z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:YhV raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:YhV rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:YhV stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:YhV sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YY3 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDK O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YQa O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YhV bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yee caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Ya1 start ws.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QdOz.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOz.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Lemma row_at u:reached Yb9 caller Yxs u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YEh u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y7v Yuy YTj outside_transaction(proj1 raw_push_closed)_ _(proj1 raw_loop_receipt_path)caller u Yxs(proj1 Mc)At eq_refl)as(z&Path&Inside).
pose proof Storage as St.
pose proof(YjGR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr&_&Early0&_).
assert(B:Before z).
{ refine(Yksc YVi before_leaf Yuy Y1c Yb9 caller Before(proj1 Mc) (YjDY O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j) (YjDa O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0) (YjDc O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)Yb9 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }
destruct St as(_&Fre&_&Rows&_).
destruct(YjDM O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp&H&_).
exact(YlcH O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B(cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End QdqE.
Module QdqF.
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
Import Qay Qdc QPM QaP QaX QWA QbY QET QOD QhA Qkb QzZ QaH Qap QfF Qqh QaL Qa9 QvP Qh5 QyK QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z Qas5 QaQ QiF Qef Qnj Qha QgV Qaem Qow QhI Qbl Qdx QbBh QahY ProtectedGlobal Qcs7 QbF Qac QcmW QcmU QaT Qas Qat Qhl Qccb Qab Q1K QbN Qbs QPZ Q92 Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqp QU Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 QcrA QcrE Q82 Qcmc QkC Qcrn QUM Qcro Qd0q.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai QaM QaW Qav QAc Qa5 Qkx QbB QbL Q7S Qaf Qcqz.
Import Basic HostMemory.
Import Qcl Qcn Qfl Quc QcR Qej IRBackCapBuilderShift.
Import QdOz QdP0 QdPW QdPE Q82 QdPX QdPY QdPZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdqE QdqA QRB Q2f QdPb Qkx Qay QbM QYx Qbl QAc QkC QPZ Qav QaQ QaL QNW.
Definition YlcI:=match enclosing_on_spine Yuy YTj Yksb Yee with Some p=>p|None=>panLang.Skip end.
Definition YlcJ:=match YlcI with Seq _ q=>q|_=>panLang.Skip end.
Example YlcK:enclosing_on_spine Yuy YTj Yksb Yee=Some YlcI/\ spine_clear YKe Yuy Yee=true/\ YlcI=Seq Yuf YlcJ/\excludes_site YTj Yksb YlcJ=true/\ forallb(YaD YTj Yksb)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message YTj(fst(snd(snd item))))(functions guestAst)=true/\ owned after_message YTj QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:Ye1 after_message QG.entry_call=[Yee].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start Yxs u ->exists caller,reached QG.entry_call start Yee caller/\reached Yee caller Yxs u.
Proof.
intros M At;destruct(YksT after_message YTj(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At(eq_refl:YTj Yxs=true))as(o&x&O&Ro&Inside).
pose proof(Yc7 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.
Lemma YlcL(caller u:S):mapped caller ->reached Yee caller Yxs u ->reached Yb9 caller Yxs u.
Proof.
intros M A;destruct YlcK as(L&Clear&B&Off&Cl).
destruct(Y7v Yuy YTj Yksb Cl _ _ L caller u Yxs(proj1 M)A eq_refl)as(w&Path&Inside).
pose proof(Yksi YKe Yuy _ w _ caller Path Clear eq_refl)as P1.
apply(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark YKe].
destruct(Ya3 _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply reached_trans;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(YaR _ _ Cl YlcJ x Yxs u(YfE _ _ _ _(YN _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))Edge)Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem YlcM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ykqy start lower ->forall u,reached QG.entry_call start Yxs u ->exists bo raw(Q:footprint),Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 raw/\ YEh u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller&At&Inside).
destruct(YkrL start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybk(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&_) &_&_).
rewrite<-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller D M Base At U P World Layout Storage Pk _ u(YlcL caller u(path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem YlcN:YjL Yuf Ylc0.
Proof.
refine(Ykil 14 _ _ _).
- refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YlcM input ctxt s0 k 0 D(fun p s r t A E=>Ykim 14 s0 k p s r t Late A E)U1 P1(Ykr0 input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold Yuf in J;rewrite YaO in J;cbn[work_layer]in J;unfold Yam in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;try solve[injection J as<-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as<-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as<-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V(dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(Ylc1 s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End QdqF.
Module QdqG.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw Qcy Qb6 Qfk Qak Qem QbL Qgc QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QbL QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL SiteTracker Qaq.
Import Qf1 QcK QcR Qej.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRH QdRK QaH QyN QdRM QdRU QdRT QdRV QdRX QdRe QdRq QaM QdRr QdUH QdU0.
Definition YlcO p f:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)p s ->forall q x args b ls rt,lreach p s q x ->YJ q f args ->QJ.entry_call x f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))).
Theorem YlcP flag:YlcO Yae(edit_f flag).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn) (Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)en Root q e args b ls rt L H E t R.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(Ykzg input ctxt s0(k+1)0(Ycw 1 en)D U1 P1 Res(Yg3 1 _ _ _ _ Root)ltac:(change(1<=clock en+1);lia))as(first&bo&arr&pl&rows&n&bs&ws&Init&Body&Input&Mf&Output&Low&Sponge&Bo&Arr&Code&_).
destruct(Yi8z flag en e q args L H)as(mid&tail&Fresh& -> &Way).
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)H E)as Call.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Call R))_ rr tt w Run NT Work)|vm_compute;discriminate].
pose proof(Yg3 1 _ _ _ _ R)as Raised.
assert(Ne:clock e<>0)by(destruct E as(? &_&_&T);exact T).
assert(Above:reached b(set_locals ls(dec_clock(Ycw 1 e)))clear_storage(Ycw 1 t))by(rewrite YN2 by exact Ne;exact Raised).
exact(Ykzd flag tail b ls rt(Ycw 1 t)input ctxt s0(k+1)first(Ycw 1 en) (Ycw 1 mid) (Ycw 1 e)1 bs pl rows n bo arr ws D U1 P1 Init(fun u v r Ru Run Tv G=>Body u v r Ru Run ltac:(lia)G)Input(Yg3 1 _ _ _ _ Root) (YHf 1 _ _ _ _ Fresh ltac:(discriminate)) (Yl03 _ _ _ _ _ Way)ltac:(change(1<=clock e+1);lia)Mf Output Low Sponge Bo Arr Code(more_entry 1 _ _ _ _ _ _ E)Above ltac:(change(1<=clock t+1);lia)).
Qed.
End QdqG.
Module QdqH.
Import QcVb Qra QCp.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU Qan Qah QQ QbF Qac Qai QJ QbR Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3 Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab Qaf QJ QY Qby Qak QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR Qkx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QcrA Qcqq QdRy QdS0 QdS3 QdS2 Q39 SiteTracker Qcrn Qcr8 Qcr2 QdSF QdRz Q7S.
Import lemmas.
Import Qaq Qcr6 QcB Qan QSC Qaj Qaw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QcJ Qhv Qai QdJE QdQv QdQu QdQx Q7s Q3l QdQr Qaf QdR2 QBZ Qab QKV QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QdRF.
Import words.
Import QdRH QdRJ QdRK QdRr QdRe.
Import finite_map.
Import Q7S QdP0 QdPE Qa5 QU QdS4 Qd9O Qd8A Qab.
Import words.
Import QdSE QdSO QdSI.
Import Qdkj QdRz QdSD QdSF QdS6 QEy IRBackCapBuilderShift.
Import Qdkk QdqG Qdki QdU0.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yee caller.
Hypothesis Work:Ya1 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjDV O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb9 caller q x ->lreach Yee caller q x ->CreditInv x ->YJ q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyf start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(QcrA.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(Ybz _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex))Here En)as At.
pose proof(YN _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex)))as C.
destruct(Yl0K input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKy O item bs arr tx msg(YyY bo rcs j).
Hypothesis Scratch:Yb5 caller YcZ YcY YG.
Lemma credit_first(x y:S):reached Yb9 caller sender_credit x ->lreach Yee caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QSC.sender_operand;YiqF "gra"]).
destruct(YjCf(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YJ sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjDc O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yaa _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjBL O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl0P create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl0N input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem YlcQ q x args b ls rt:Pk caller ->L caller ->lreach Yee caller q x ->YJ q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YVi ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjDY O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YN _ _(proj1 mapped0)_ _ Rc) (conj(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(Qdki.paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Theorem credit_ready_work:ready_work false.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts)caller Rc(out&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&outer&src&Addr& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out0&del&Work&Layout&Storage&Q&_) &Top&Own&Live)q x args b ls rt Lex Here En.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
pose proof(proj2(proj1 Layout))as High.
refine(YlcQ O ws item bs pl rows n bo arr tx log buf msg fence first Layout(w2n out+96)outer src ltac:(lia)ltac:(lia)input ctxt s0 k caller D U P Rc Work be0 rcs skey fee j(proj1(proj2(proj2 Storage)))_(proj1 Storage)q x args b ls rt Q Live Lex Here En).
intros a len I;exact(proj1(proj2 Storage)a len(or_introl I)).
Qed.
Theorem YlcR:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)Yae en ->forall q e args b ls rt,lreach Yae en q e ->YJ q(YDe false)args ->QJ.entry_call e(YDe false)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(Ya8 _ _ _(Yab _ _ Yl0W(Yi9 13 _ credit_ready_work))).
intros input ctxt s0 k(Joint&W)en R q e args b ls rt L H E.
destruct(Yl0J false en e q args L H)as(site&body&ps&sh&val&u&Path&Call&Run&Sh&Shape&Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)Yee caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W(Ycw 13 caller)(Yg3 13 _ _ _ _ Rc)(Yl0p _ _(Joint caller Rc))q(raised 13 e)args b ls rt(YjTb 13 _ _ _ _ Tail)H(Ykih 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs&_&_&Tick);rewrite(Ykig 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step(raised 13 y)(Yvq 13 _ _ _ _ Ry)r(raised 13 t)n(YBl 13 _ _ _ _ Ev N)N _).
rewrite Y1Y;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End QdqH.
Module QdqI.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQY Qbt QfZ Qbfw Qas QZ QT QU QC1 Qdv QQp QcH6 Qmv Qan Qah QaE QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ QTe QcPz Qfb Qsv QDM QkY QY QN Qc5 QG Qaz Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclM.
Import QdRb QhE QdLT Qf1 QdLX SiteTracker Qa6 Qaq.
Lemma nonce_locals ls rt(key:word 64):lookup_code Yi(strlit "increment_nonce") [ValWord key]=Some(Yh guestFn_increment_nonce,(ls,rt)) ->FLOOKUP ls(strlit "amount")=None/\ FLOOKUP ls(strlit "h")=None.
Proof.
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_&&_)%bool;[|discriminate].
intros[= <- <-];split;vm_compute;reflexivity.
Qed.
Import QdU5.
Theorem priced_creation_nonce stamp input ctxt initial k(entry marked:S)q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yev st ->reached Yev st creation_body entry ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->lreach creation_body entry q marked ->YJ q(strlit "increment_nonce")args ->QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->YcU stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->QdU0.cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Init)Route)as M.
destruct(Ykzl _ _ _ _ _ _ _ M Msg Storage Path Here)as(z&AtZ&Execute&AtMark& -> &Data&Dom&Byte&Named).
clear Path Here.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yho7 entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y8h z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:YcU stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YtI stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YJH entry z Data Dom Byte Links)as W.
pose proof(Yu6 z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y8p z marked _ _ Execute)as(pc&ls&sh&rv&fin& (argv&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(Ym7 z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiSL stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YQX en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yca en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yed _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(Ym7 fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(Yl8 creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ Route V))). }
exact(QdU1.Yl4N _ _(MarkBuilderWalkWriter.attempt_writer_destroys stamp nonce_rest account_reach(fun _=>false)MarkBuilderWalkAccounts.nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Amount Tu Arg(or_intror Ku)J Sponge(fun _ _ _=>N.le_0_l _) (pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf))).
Qed.
End QdqI.
Module QdqJ.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQY QfZ Qas QT QC1 Qmv QaE QaM QcZ Qd7 QbRY Qkm QJ QcTo QcU0 QlZ Qagy Qfb Qsv QDM QkY QY QN QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclM.
Import QhE QdLX SiteTracker.
Import QdRc QdRK QdRZ QdRY Qcxl Qcn QcR Qej QrC Qcy Qb6 QbL Qaw QaX Qbw QdqG QdqI.
Theorem covered_creation_nonce:YlcO creation_body(strlit "increment_nonce").
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn) (Yab _ _(Yi9 3 _ Ycn)(Yi9 3 _ Yei)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+3)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Ykzj input ctxt s0(k+3)1(Ycw 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yg3 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry).
destruct Entry as(_&Sp&Pl&_& (BL&Lb&Ba&Atx&_) &_&Key&_&_&_&Msg&Seed&Links&_& (ws0&kb&X&Old) &_).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws0 kb X(Ycw 3 c)Old)as(stamp&Pin).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct(Ykzi _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(YdUo _ _(proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick)DC)))as Route.
assert(LX:w2n log+YP<=w2n tx)by lia.
exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st D U0 P0 Init Route Msg(Yhq3(Ycw 3 c)c _ _ _ _ _ _ _ eq_refl Seed) (YJH(Ycw 3 c)c eq_refl eq_refl eq_refl Links)BL ltac:(lia)ltac:(lia)ltac:(lia)L H E(pinned_frame stamp(Ycw 3 c)c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin)e R).
Qed.
End QdqJ.
Module QdqK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QQ QJ QY Qfk Qem Qgc QeN Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ Qhv QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu QdQx Q7s Q3l QdQr Qaf.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy QdR2 QBZ Qab QKV QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRH QdRK QdRL QaH Qdg QyN QdRM QdRZ QdDo Qkm Qoj Qaj QaL Qdr QZ.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Lemma creation_direct_memory(c x:S)q args:mapped c ->lreach creation c q x ->YJ q(strlit "destroy_storage")args ->Yx x=Yx c.
Proof.
intros M L H.
cbv[Yh guestFn_process_create_message body]in L.
destruct(Qkm.Yfy _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&_&_&Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QdF0.YXr c _ _ b ls rt YbAV M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QdDo.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&_&_&Tail).
destruct(QdDo.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z&_&Later)].
- destruct(QdDo.lreach_plain _ _ _ _ _ First)as(_& ->).
exact(YkzL _ _ _ Run).
- pose proof(QdDo.Y5N _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Import QdqG QdUH.
Theorem direct_creation_destroy:YlcO creation(strlit "destroy_storage").
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn Ykzk)).
intros input ctxt s0 k((M&_) &Empty)c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(Y8 _ _ _ _ L)as Lex.
pose proof(YN _ _(proj1 Mc)_ _ Lex)as Cx.
destruct(Ykgs x args b ls rt Cx E)as(-> &_).
destruct(YjOw(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_& ->).
pose proof(reached_trans _ _ _ _ _ _ R(QcK.Ybz _ _ _ _ _ _ _ _ _ Lex H E))as Site.
intros rr tt w Run NT Work;eapply N.le_trans;[refine(zero_work _ _ M Site _ rr tt w Run NT Work)|vm_compute;discriminate].
destruct(Empty c R)as(tx&tab&Ts& (Access&Slot) &Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ Yan x tx 32 tab/\YeB x tab).
unfold Yan,YeB,Yl;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdqK.
Module QdqL.
Import Qra.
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
Import extra.
Import alist.
Import QbjV QbZ Qup Qas QZ QT QU Qwr QaE QQ Qac QJ Qab QlZ QFo QcWk QcTm Qfb QY QN Qby Qcp QkF QiM Qat.
Import words alignment.
Import QbMH QbMJ Qab Qae QcQb QbZ QfZ Qaz Qdv Qac QZ QT QU Qcs Qaa Qap QaG QQ QJ QY QN QG Qby Qcp QcWg QcWh QcWj QcWl QcTm Qfb Qas QbR Qai QaE.
Import SourceAllocation.
Import SourceSemantics.
Import Qah QHj QG2 Qav Qa6 Qdl QcK Qwa Qf1 QFj QdLT Qra QbZ Qas QZ QT QU Qaa QbAw QaE QQ QJ QFo Qfb Qsv QN Qby Qcp QkF QiM Qat.
Import Qbh4 QbjV QiV SiteTracker Qcs QaG Qap QcTm.
Import QAL QdLM QdLN QdLU QdLV QdLW QdLX QdLY QdLZ QdLa QdLO QdLb QhE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Import QdRf Qf1 QcPz Qcl9 QTx.
Example direct_finish_closed:excludes_site YiV Ykzp create_body=true.
Proof. vm_compute;reflexivity. Qed.
Import QdU6.
Section TrackCache.
Context(cacheTag:YfQ).
Theorem root_finish_destroys input ctxt s0 k dd lower(en:S)child bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w 2701131776 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yev dd ->reached Yev dd create_body en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->YbC en log ->Ya en(strlit "child")child/\ Ya en(strlit "msg")msg ->YF en child ->YH child ->Yav en ->install_key bs msg tx fence first en ->Yy2 en msg ->late_run lower create_body en ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->QdU0.cheap_destroys create_body en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn(Hc&Hm)A Fr Links Saved Placement Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(QdU1.Yl4N _ _(QdU1.cheap_through finish_names Ykzp create_body en(proj1 finish_closed)direct_finish_closed(proj1 Me)_)).
intros f c x args b ls rt N Ac Here En.
unfold finish_names,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&Gap&Fits&_&_&_&_&_&_&_&Fit).
destruct(create_tail_reached en x c args child msg Me A Hc Hm Ac Here)as(len&cc&V1&V2&Narg&Small&Size&Msg1&_&Fee).
pose proof(path_mapped _ _ _ _ Me V1)as Mcc.
assert(Hcc:Yn cc hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> &Code&Len&Bound&Heap&Gl& (m0&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as<-.
set(x0:=set_locals ls(dec_clock x))in*.
assert(At:reached create_body en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(YW6 en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(YgqJ en cc x0 child _ Fee Gl High)as(Safe&Wd).
assert(Pass:Ycb en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(Y4d en x0 bs tx msg fence first _ _ Q0 Q0(fun _ _ I=>or_introl I)Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct Saved as(key0&wide&Slot&Tables&Query).
destruct(Placement key0 Slot)as(Ak&Lk).
pose proof(Y8h en bs tx msg fence first wide key0 Tables Ak Lk Query)as Held.
assert(MsgSame:Yl x0 msg 32=Yl en msg 32).
{ destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
unfold Yl;apply W0;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiRj cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(YtH en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:YbC x0 log)by exact(Yl8 create_body en _ x0 log(proj1 Me)ltac:(split;reflexivity)At Jn).
refine(MarkAccessAny.set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X D Base U P Rd(reached_trans _ _ _ _ _ _ Rf At)BL LT Work Jx(Yca en x0 bs tx msg fence first key Pass Held)Code Len Addr Lx(late_reached _ _ _ _ _ Late At)Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdqL.
Module QdqM.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfZ Qas QZ QT QU QC1 Qdv Qmv Qah QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QkY QY QN QG QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QclM.
Import QhE QdLT Qf1 QdLX SiteTracker.
Import QdRc QdRK QdRZ QdRY Qcxl QrC Qai Qaw QaX Qa6 Qaq.
Import QdRf QdRn QdRo QdBj Qcl8 QclA QdBb QiM QTx Qab Qag QbR ProtectedGlobal QZ Qap QcK QaG Qhr QdF0.
Local Abbreviation finish:=(Yh guestFn_create_finish).
Lemma bind_child_finish(s:S)ls rt child msg:code s=Yi ->Ya s(strlit "child")child ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]finish ls rt ->Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch Ms(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch,Ms in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-;reflexivity|discriminate L].
Qed.
Import QdU0 QdqL.
Theorem priced_root_deposit input ctxt s0 k d(s x:S)q args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yev d ->reached Yev d Yjy s ->lreach Yjy s q x ->YJ q(strlit "create_finish")args ->QJ.entry_call x(strlit "create_finish")args b ls rt ->Yl00(Ycw 2 s) ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros D start U P Init Path L H E(child&msg&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&wide&Ch&Ms&Fr&Geo&J&Owned&Room&Data&Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Init Path))as Map.
pose proof(Y8 _ _ _ _ L)as Visit.
destruct(QdBj.finish_tail s child msg Map Ch Ms q x args Visit H)as(-> &Cu&Mu&Ex).
pose proof(path_mapped _ _ _ _ Map Visit)as Mx.
pose proof(QdF0.YXr x _ _ b ls rt finish Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Path(QcK.Ybz _ _ _ _ _ _ _ _ _ Visit H E))as Route.
assert(Act:YF en child).
{ change(YF(Yj x)child);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord child)s))(strlit "ev")=Some(ValWord child)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Je:YbC en log).
{ pose proof(Yl8 Yjy s finish en log(proj1 Map)ltac:(vm_compute;split;reflexivity) (QcK.Ybz _ _ _ _ _ _ _ _ _ Visit H E)J)as Je;exact Je. }
destruct(Yiuv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(Ycw 2 s)en child Map Geo Owned Room Ex Data)as((Links&world&kb&X&Old) &_&Key).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first world kb X en Old)as(stamp&Pin).
pose proof Old as(_&item&address&L0& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y7S input ctxt s0 k d D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Geo as(BL&Lb&Ba&Atx&_).
refine(root_finish_destroys stamp input ctxt s0 k d 0 en child bs pl rows n bo arr tx log buf msg fence first world kb X D(Yaa _ _ _ D)U P Init Route BL ltac:(lia)Work Je(conj(bind_child_finish x _ _ _ _(proj1 Mx)Cu Mu E)(Yjx5 x _ _ _ _ _(proj1 Mx)Cu Mu E))Act Fr Links Key _(fun _ _ _=>N.le_0_l _)Pin).
exact(YKr(Ycw 2 s)en msg ltac:(unfold Yl;now rewrite(f_equal(@memory _ _)Ex:memory en=memory s))Place).
Qed.
End QdqM.
Module QdqN.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QT QC1 Qmv QaM QcZ Qd7 QbRY Qkm QJ QcTo QcU0 QlZ Qagy Qfb Qsv QkY QY QN QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclM.
Import QhE QdLX SiteTracker.
Import QdRc QdRK QdRZ QdRY Qcxl Qcn QcR Qej QrC Qcy Qb6 QbL Qaw QaX Qbw QdRp QdRn QdRf QdRe QdRF QdqG QdqM.
Theorem covered_creation_finish:YlcO creation_body(strlit "create_finish").
Proof.
unfold YlcO.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn) (Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(Yfa(set_clock k s0)M0 B(Yfb _(proj1 M0)Sites0))as(U0&P0).
destruct(Ykzi _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(YdUo _ _(proj1 M0)(reached_trans _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick)DC)))as Route.
destruct(Ykzo c x q args L H)as(post&FromC&InTail).
pose proof(reached_trans _ _ _ _ _ _ Root FromC)as Visit.
pose proof(Yl01 input ctxt s0(k+2)0(Ycw 2 post)D Meter U1 P1(Yg3 2 _ _ _ _ Visit)ltac:(change(2<=clock post+2);lia))as Data.
exact(priced_root_deposit input ctxt s0 k st post x q args b ll rt D U0 P0 Init(reached_trans _ _ _ _ _ _ Route FromC)InTail H E Data e R).
Qed.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
End QdqN.
Module QdqO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qfk Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr Qav.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 Qav QcK QcR.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbF8 Qca QdRH QdRK QdU0 QsT.
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Definition outside_price(start:S)p(s:S):=cheap_destroys p s.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Lemma YlcS:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)driver).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn YwR)).
intros input ctxt s0 k((M&_) &A)s Root e Way.
destruct(Yb4F _ _ _ _ Root Way)as[E|[E|[E|[E|(h&H&R)]]]];try discriminate E.
intros r t n Ev NT W;exact(A h H e r t n R(path_mapped _ _ _ _(path_mapped _ _ _ _ M H)R)Ev NT W).
Qed.
Definition route_price(start:S)p(s:S)f:=forall q x args b ls rt,lreach p s q x ->YJ q f args ->QJ.entry_call x f args b ls rt ->outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:YiV clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names:mapped s ->routes p names=true -> (forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(YfVk _ _ _ _ Visit)as[L|(q&x&f&args&b&ls&rt&L&H&E&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YK4 _ _ _ _(lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(YeI _ _ YkzK x f args b ls rt C E A)as Ex.
pose proof(YaR _ _ YkzK b(set_locals ls(dec_clock x))_ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:mapped start ->reached QG.entry_call start p s -> (exists ps sh,FLOOKUP Yi f=Some(ps,(b,sh))) ->outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(reached_trans _ _ _ _ _ _ R(Y8 _ _ _ _ L))as A.
pose proof(QdF0.YXr x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _(QcK.Ybz _ _ _ _ _ _ _ _ _ A H E)).
Qed.
Lemma route_depth0_prepare start:mapped start ->outside_body start(Yh guestFn_set_delegation) ->outside_body start(Yh guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_depth0_prepare)s[strlit "set_delegation"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "set_delegation") (Yh guestFn_set_delegation)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_frame_prologue start:mapped start ->outside_writer start(Yh guestFn_frame_prologue)(strlit "move_ether") ->outside_body start(Yh guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_prologue)s[strlit "move_ether"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->outside_body start(Yh guestFn_frame_prologue) ->outside_body start(Yh guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_start)s[strlit "frame_prologue"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "frame_prologue") (Yh guestFn_frame_prologue)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_process_message start:mapped start ->outside_body start driver ->outside_body start(Yh guestFn_frame_start) ->outside_body start(Yh guestFn_depth0_prepare) ->outside_body start(Yh guestFn_process_message).
Proof.
intros M Driver H1 H2 s R.
refine(outside_routes start(Yh guestFn_process_message)s[strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "run_frames") (Yh guestFn_run_frames)M R ltac:(vm_compute;do 2 eexists;reflexivity)Driver).
- exact(delegate_body _ _ _(strlit "frame_start") (Yh guestFn_frame_start)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(delegate_body _ _ _(strlit "depth0_prepare") (Yh guestFn_depth0_prepare)M R ltac:(vm_compute;do 2 eexists;reflexivity)H2).
Qed.
Lemma route_process_create_message start:mapped start ->outside_writer start(Yh guestFn_process_create_message)(strlit "create_finish") ->outside_body start(Yh guestFn_process_message) ->outside_writer start(Yh guestFn_process_create_message)(strlit "increment_nonce") ->outside_writer start(Yh guestFn_process_create_message)(strlit "destroy_storage") ->outside_body start(Yh guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start(Yh guestFn_process_create_message)s[strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->outside_body start(Yh guestFn_process_create_message) ->outside_body start(Yh guestFn_process_message) ->outside_body start(Yh guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start(Yh guestFn_process_message_call)s[strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_create_message") (Yh guestFn_process_create_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
Qed.
Lemma route_process_transaction start:mapped start ->outside_writer start(Yh guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->outside_body start(Yh guestFn_process_message_call) ->outside_writer start(Yh guestFn_process_transaction)(strlit "increment_nonce") ->outside_writer start(Yh guestFn_process_transaction)(strlit "create_ether") ->outside_writer start(Yh guestFn_process_transaction)(strlit "set_account_balance") ->outside_body start(Yh guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start(Yh guestFn_process_transaction)s[strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->outside_body start(Yh guestFn_process_message_call) ->outside_body start(Yh guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_process_unchecked_system_transaction)s[strlit "process_message_call"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
End QdqO.
Module QdqP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qfk Qem Qgc QeN Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 QcK.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhw QdRH QdRI QdRJ QdRK QdRr QdRe Qck.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import QdU0 QdqO.
Lemma child_price(start s:S):mapped start ->outside_body start driver ->reached QG.entry_call start Y0R s ->outside_price start Y0R s.
Proof.
intros M Driver R e At.
destruct(YmO _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdF0.YXr x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(Driver _(QcK.Ybz _ _ _ _ _ _ _ _ _ Ac Here En)e(reached_trans _ _ _ _ _ _ Inside At)).
Qed.
Definition root_move(start:S):=forall x en,reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->clock en+2<=clock x ->route_price start prologue en(strlit "move_ether").
Theorem move_of_root start:mapped start ->outside_body start driver ->root_move start ->outside_writer start prologue(strlit "move_ether").
Proof.
intros M Driver Root en Visit q u args b ls rt L H E e R.
destruct(YkzI start en(proj1 M)Visit)as(st&At&Eq&T&From).
destruct(YkzH start st(proj1 M)At)as(x&Ex&Tx& [Launch|(Child&Into)]).
- exact(Root x en Launch Visit(eq_trans Eq Ex)ltac:(lia)q u args b ls rt L H E e R).
- pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ L)H E)as Call.
exact(child_price start x M Driver Child e(reached_trans _ _ _ _ _ _ Into(reached_trans _ _ _ _ _ _ From(reached_trans _ _ _ _ _ _ Call R)))).
Qed.
End QdqP.
Module QdqQ.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QZ QT QU QC1 Qmv QaM Qd7 Qac QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QkY QN QG QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QclM.
Import QhE Qf1 QdLX SiteTracker.
Import QdRc QdRK QdRZ QdRY Qcxl Qcl Qcn QcR Qcy Qb6 Qaw QaX.
Import QdRf QdRn QdRo QdBj Qcl8 QclA QdBb QiM Qab Qag QbR ProtectedGlobal QZ Qap QcK Qhr QdF0.
Import QdS7 QFk QFg QaW QvZ Qbd Qsi QcTn QzM Qau QnI QdSB QdSA QdRe QdRF QdRr.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import QdU7.
Theorem prepared_priced:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)move en ->forall msg src dst,Yl0X en msg ->Yl en msg 16=panSem.Word src ->Yl en msg 32=panSem.Word dst ->Ya en(strlit "sender")src ->Ya en(strlit "recipient")dst ->QdU0.cheap_destroys move en).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&M&Sites&_)en Pro msg src dst(bs&pl&rows&n&bo&arr&tx&log&buf&fence&first&sender&recipient& (ws&kb&X&Old) &BL&LT&Live&J&From&To&SR&RR)A B Snd Rcp.
unfold start_setup in D.
rewrite A in From;injection From as<-.
rewrite B in To;injection To as<-.
destruct(Yfa(set_clock k s0)M(Yaa _ _ _ D)(Yfb _(proj1 M)Sites))as(U&P).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&d&Q&Init&Route).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof Old as(_& ? & ? &L0& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y7S input ctxt s0 k d D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct Old as(_&item&address&inner&Placed&_&JGap&_&Rows&Sep).
assert(Gap:YpC log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(YiRq input ctxt s0 k d move en bs pl rows n bo arr tx log _ msg fence first D Init Route(proj1 Live)J)as(High&Order&Buf&_&_&Cap).
pose proof(proj1 Live)as(? & ? & ? & ? &_&_&_&_&_&_&_&_&BG&_).
destruct(YDq input ctxt s0 k d D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ d _ en C(proj2 block_pointer_after_init)Route)),B' in BG;injection BG as ->.
exact(QdU1.Yl4N _ _(MarkBuilderWalkTransfer.transfer_destroys_any input ctxt s0 k ws item inner en 0 buf address(w2n tx)kb bs pl rows n bo arr tx log msg fence first src dst D Pro Work Gap High(conj Rows Placed)Live U P(fun _ _ _=>N.le_0_l _)Sponge Snd Rcp SR RR Order Buf BL LT J Cap)).
Qed.
End QdqQ.
Module QdqR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw Qcy Qb6 Qfk Qem QaI QbL Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QbL QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 QcK QcR Qej.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import QdRH QdRJ QdRK QdRr QdRe.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import QdS7 QdS8 QdS9 QdSA QcTQ QhQ QeW Qbr QcHd Q44 Qbk Qab Qaw QdRM Qej QcR QZ QbL Qcy Qb6 QU.
Import finite_map.
Local Abbreviation move:=(Yh guestFn_move_ether).
Definition prepared_move(en:S):=exists msg src dst,Yl0X en msg/\ Yl en msg 16=panSem.Word src/\Yl en msg 32=panSem.Word dst/\ Ya en(strlit "sender")src/\Ya en(strlit "recipient")dst.
Import QdqP QdU0 QdqG QdqQ QdqO.
Theorem move_of_prepared:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)move en ->prepared_move en ->cheap_destroys move en) ->covered_starts(fun _ _ s0 k=>root_move(set_clock k s0)).
Proof.
intro Cheap.
refine(Ya8 _ _ _(Yab _ _(Yab _ _(Yab _ _ Ye5 Ycn)Yei)Cheap)).
intros input ctxt s0 k(((D&Facts) &Meter&_) &Pay)x en Rx Ren Eq Time q u args b ls rt L H E e R.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &Setters&Auth&_).
destruct(YiQN input ctxt s0 k x 0 D U P Setters(proj1 Auth) (N.le_0_l _)Rx)as(ev&rec&Root&Gap&_&Fr&Floor).
pose proof(Yas _ _ _ _(Y8 _ _ _ _ L))as T.
pose proof E as(? &_&_&Ne).
destruct(Ycd _ _ _ U1 P1)as(U2&P2).
destruct(Yl0c input ctxt s0 k 1 x en ev rec D U2 P2 Sys Tx Res(YiC _ _(YiC _ _ Setters)) (Ym0 _ 0 2 ltac:(lia)Auth)ltac:(lia)Rx Ren Eq Root Fr Floor Gap)as(msg&Link&Msg).
pose proof(path_mapped _ _ _ _ M Ren)as Men.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals en=globals x);exact(proj1 Root)).
pose proof(Ycr en ev 112 Men Fr ltac:(lia)eq_refl)as Dom.
destruct Msg as[Zero|Prep];[exfalso;exact(Yl0d en u ev msg q args Active Dom Link Zero L H)|].
pose proof Prep as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &src&dst&_&_&_&_&_&From&To&_).
pose proof(Y8 _ _ _ _ L)as Visit.
destruct(Yhpa en u q args b ls rt ev msg src dst Men Visit H Active Dom Link From To E)as(-> &Sender&Recipient).
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _ Visit H E)as At.
pose proof(Ydb4 en u q args(proj1 Men)Visit H)as Data.
set(st:=set_locals ls(dec_clock u)).
assert(Mem:memory st=memory en)by exact(f_equal fst Data).
refine(Pay st(reached_trans _ _ _ _ _ _ Ren At)_ e R).
exists msg,src,dst;refine(conj(Yl0a en st msg(f_equal snd Data) (eq_trans(proj2(path_mapped _ _ _ _ Men At))(eq_sym(proj2 Men))) (reached_byte_order _ _ _ _ At) (fun a _=>f_equal(fun m=>m a)Mem)Prep)_).
unfold Yl in From,To|-*;rewrite Mem;auto.
Qed.
Theorem YlcT:YlcO(Yh guestFn_frame_prologue)(strlit "move_ether").
Proof.
assert(V:covered_starts(fun _ _ s0 k=>root_move(set_clock k s0))).
{ refine(move_of_prepared _). refine(Ya8 _ _ _ prepared_priced).
intros input ctxt s0 k Paid en Visit(msg&src&dst&Prep&From&To&A&B).
exact(Paid en Visit msg src dst Prep From To A B). }
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ YlcS V))).
intros input ctxt s0 k((M&_) &Driver&R);exact(move_of_root _ M Driver R).
Qed.
End QdqR.
Module QdqS.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qfk Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QMv QWd QPV.
Open Scope N_scope.
Import QcJ QdJE.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YF4 YtJ Yid.
Import QdQv QdQw QdQu Q7s Q3l QdQr.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQy Qab.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QWI QdRF QdRG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRH QdRK QaH QyN QdRM QdRa QdRd QdqG QdqH QdqJ QdqK QdqN QdqR Qdkk QdUH QdqO.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem YlcU:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(Ya8 _ _ _(Yab _ _ Ycn Yl4O)).
intros input ctxt s0 k((M&_) &A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ycn YlcS) (Yab _ _ YlcT(Yab _ _ covered_creation_finish(Yab _ _ Depth(Yab _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M&_) &Driver) &V&F&D&N&C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _ Call(Yab _ _ live_writer(Yab _ _(YlcP false)(Yab _ _ YlcR(YlcP true))))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
Qed.
End QdqS.
Module QdqT.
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
Import QT QaQ QJ QaT Qlc QbY QaF1 QiF Qab.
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
Import Qem QeN Qbe Qap Qa7 Qum Qab QbM QaP Qf0 QT.
Import FrameIterationWork QJ Qbq.
Import Qds QeC Qhc Qfo QmY QjS Qfl QdKK QdJK QdJj QdJY QdOs QdOw Qcg QdpO QFv.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdpP QDg QdU0.
Definition YlcV:= (strlit "destroy_storage",YiL)::signed_list.
Definition YlcW:=List.map strlit["destroy_account";"modify_state_commit";"clear_account_preserving_balance";"create_ether";"increment_nonce";"move_ether";"set_account_balance";"set_code";"create_finish";"frame_prologue";"frame_start"].
Definition YlcX:=Eval vm_compute in List.fold_left signing_step YlcW YlcV.
Lemma marked_checked:List.fold_left signing_step YlcW YlcV=YlcX.
Proof. vm_cast_no_check(eq_refl YlcX). Qed.
Theorem YlcY {F:Type} (root:prog 64)(start:state 64 F):cheap_destroys root start ->List.Forall(YaW root start)Ysn ->List.Forall(YaW root start)YlcX.
Proof.
intros A G;rewrite<-marked_checked.
apply(Yp4 signing_step(List.Forall(YaW root start)) (signing_step_ok root start)YlcW YlcV).
constructor;[|exact(signed_list_ok root start G)].
intros ps p sh D;vm_compute in D;injection D as _<- _.
intros u o v h R _;exact(A u R o v h).
Qed.
Eval vm_compute in List.map snd(List.firstn 12 YlcX).
End QdqT.
Module QdqU.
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
Import QT QaQ QJ QaT Qlc QbY QaF1 QiF Qab.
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
Import Qem QeN Qbe Qap Qa7 Qum Qab QbM QaP Qf0 QT.
Import FrameIterationWork QJ Qbq.
Import Qds QeC Qhc Qfo QmY QjS Qfl QdKK QdJK QdJj QdJY QdOs QdOw Qcg QdpO QdOx QFv.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdpP QdU0 QdqT.
Definition YlcZ:=List.map strlit["refill_frame_state_gas";"frame_halt";"frame_exception";"frame_start"].
Definition Ylca:=Eval vm_compute in List.fold_left signing_step YlcZ YlcX.
Lemma Ylcb:List.fold_left signing_step YlcZ YlcX=Ylca.
Proof. vm_cast_no_check(eq_refl Ylca). Qed.
Definition YfO:=Yh guestFn_frame_start.
Eval vm_compute in List.map(fun x=>Yjj Ylca(strlit x)) ["frame_prologue";"frame_start";"frame_exception";"frame_halt";"refill_frame_state_gas"].
Theorem Ylcc {F:Type} (root:prog 64)(start:state 64 F):cheap_destroys root start ->List.Forall(YaW root start)Ysn ->List.Forall(YaW root start)Ylca.
Proof.
intros A G;pose proof(YlcY root start A G)as L.
rewrite<-Ylcb.
exact(Yp4 signing_step(List.Forall(YaW root start)) (signing_step_ok root start)YlcZ YlcX L).
Qed.
End QdqU.
Module QdqV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QaN QJ QU QN.
Import Ast.
Import QT QaN Qa3C.
Import list.
Import Qa6G QaP QQ Qao Qay.
Import finite_map.
Import QN QT QU QbT QQ QJ Qao QaN QZH QaFs Qab Qay QaP.
Import FunctionalExtensionality.
Import Qbn Qu6 Qa8 QdJ1 QbM Qay.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qd0 QU QcrH QcrI Qlw Qlm QcrG QdJ2 Qb9c Qbv.
Local Abbreviation Yb1I:=(Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match Yda(fun _=>None)YjEl with Some n=>n|None=>0 end.
Lemma prefix_round_checked:Yda(fun _=>None)YjEl=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@Yb1 F YA YjEl prefix_round.
Proof. apply(YdY(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(YjEl,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(YfU YjEl eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F)i:Ya s(strlit "i")i ->evaluate(YjEl,s)=(None,u) ->Ya u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(YasS(strlit "i")YjEl 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qmv.
Definition Ylcd {F} bound(s:state 64 F) (m:N):=mapped s/\exists i n,Ya s(strlit "i")i/\Ya s(strlit "n")n/\w2n n<=bound/\w2n i<=w2n n/\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound(s:state 64 F)n:mapped s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->QbT.Ybq s(While Yb1I YjEl) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:Ylcd bound s(w2n n-w2n(n2w 0:word 64)))by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64))with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _(Yos YA Yb1I YjEl(Ylcd bound)prefix_round _ _ _ _ _ S0 E NT k W)_).
- intros a m v res u(Ma&i&x&Ai&An&Bx&Ix& ->)G Nz Pos Run Ok.
pose proof(YejL a(Var Local(strlit "i")) (Var Local(strlit "n"))i x Ai An)as D.
pose proof(YejJ(w2n i)(w2n x)ltac:(lia)ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as<-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work(dec_clock a)res u j(Ma:mapped(dec_clock a))Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64))with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(YI _ _ _ _ Run(Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step(dec_clock a)u i Ai Run)|split;[|repeat split;lia]].
unfold Ya;rewrite(Ybg(strlit "n")YjEl eq_refl(dec_clock a)u _ Run I);exact An.
- change(YA(While Yb1I YjEl))with 4;change(w2n(n2w 0:word 64))with 0;nia.
Qed.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->QbT.Ybq(set_var k v s)q n) ->QbT.Ybq s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Ypt k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Definition Ylce:N:=200000000000.
Theorem YhxH {F}(s:state 64 F)logs:mapped s ->Ya s(strlit "logs")logs ->YlL s logs<=4294967296 ->QbT.Ybq s(Yh guestFn_logs_encoded_bound)Ylce.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(Qb9c.loaded_word _ _ _ _ _(Ybj s _ _(n2w 8)L)(Qbv.loaded_word _ _)Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as<-.
refine(Yxw _ _ _ _ 5 _ _).
+refine(prefix_scan_work 4294967296 _(load_table(memory s)logs 8)_ _ _ Small(N.le_refl _)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+intros w _ a b j _ _ J;rewrite YaO in J;cbn[work_layer]in J;injection J as<-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma Ylcf {F} key sh f args tail a b(s:state 64 F)vs:extra.OPT_MMAP(eval s)args=Some vs -> (forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->QbT.Ybq(set_locals ls(dec_clock s))p a/\ forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QbT.Ybq(set_locals(locals s|+(key,v))u)tail b) ->QbT.Ybq s(DecCall key sh f args tail) (YA(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs)as[[p[ls rt]]|];[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res u]eqn:R.
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA p(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Paid res u j R ok J)as body_bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(Yaz YA tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(Cont _ _ eq_refl o final z T good H)end.
injection W as<-;lia.
Qed.
End QdqV.
Module QdqW.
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
Import Qay Qao Qdc QPM QaP QaX QWA QbY QET QOD QhA Qkb QzZ QaH Qap QfF Qqh Qa9 QvP Qh5 QUY Qsj QlT Qyj QFF Qas5 QaQ QiF Qef Qnj Qha QgV Qaem Qow QhI Qdx QbBh QahY ProtectedGlobal QBN Qcs7 QbF Qac QaT Qas Qat Qhl Qnu Qab Q1K Q92 Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QU Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr8 Qcr9 QcrA QcrE Q82 Qcrn Qcro.
Import QN QT QG QQ QJ QaM Q7S Qcqz.
Import Basic HostMemory.
Import Qcn Qfl QcR Qej IRBackCapBuilderShift.
Import QdOz QdpF QdpH QdPM QdOx Qe4 Quq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import QdpI QdqV Qao QcrI QcrO QBN.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match Ym4(Yjj receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YA enc+(Ylce+rest_price).
Lemma receipt_computed:Ym4(Yjj receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F): (forall t,reached enc en(Yh guestFn_logs_bloom)t ->QbT.Ybq t(Yh guestFn_logs_bloom)56000000000000000000) ->YbZ enc en rest rest_price.
Proof.
intro Bloom;refine(YWd enc en _ 2(YBK enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ydr,enc_work.
Qed.
Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YFF en logs safe ->YbZ enc en rest rest_price ->QbT.Ybq en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Ylcf(strlit "bound")One(strlit "logs_encoded_bound")_ rest Ylce rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y5M en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YhxH entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(YjEt entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YI _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:YjL enc receipt_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Ykrc Ycn Yei)));intros input ctxt s0 k(Facts&Callers).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdVe caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End QdqW.
Module QdqX.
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
Import Parameters SourceSemantics.
Import QN QT QU QQ QaN QaQ Qaa QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem QaN Qow.
Import alignment.
Import QhI QaM Qdx Qha Qfj Qbn Qao Qa8 Qlv QaW QG Qlm QdKE.
Definition Ylcg:exp 64:=Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))].
Definition ns_row:prog 64:=(Dec(strlit "ns")One(panLang.Load One(Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))])) (Seq(Assign Local(strlit "access_list_cost") (Op Add[(Var Local(strlit "access_list_cost")); (Op Sub[(panLang.Const(n2w 3000)); (panLang.Const(n2w 100))]); (Panop Mul[(Var Local(strlit "ns")); (Op Sub[(panLang.Const(n2w 2100)); (panLang.Const(n2w 100))])])])) (Seq(Assign Local(strlit "tokens_in_access_list") (Op Add[(Var Local(strlit "tokens_in_access_list")); (panLang.Const(n2w 80)); (Panop Mul[(Var Local(strlit "ns")); (panLang.Const(n2w 128))])])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition Ylch:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))ns_row.
Lemma Ylci {F}(s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn[eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->exists data i,Ya s(strlit "recs")data/\ Ya s(strlit "i")(n2w i) /\ ordinaryDomain(data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold Ylcg;destruct(eval s(panLang.Load One Ylcg))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s Ylcg=Some(ValWord q)).
{ exact(Ylci _ _ _ L). }
destruct A as(q&Q);pose proof(YkaE s _ _ _(proj2 M)Q L)as D.
unfold Ylcg in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite<-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as<-;exact D.
Qed.
Lemma Ylcj {F} (s:state 64 F)data i:Ya s(strlit "recs")data ->Ya s(strlit "i")(n2w i) ->eval s Ylcg=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold Ylcg;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=match eval s Ylcg with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data&i&D&I&Dom).
apply YDy in Dom as(_&Limit);change heapEnd with 33806089704 in Limit.
pose proof(YasS(strlit "i")ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[Ywl]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:Ya t(strlit "recs")data).
{ unfold Ya;rewrite(Ybg(strlit "recs")ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(Ylcj s _ _ D I),(Ylcj t _ _ K Nxt).
replace((i+1)*24+16)with(i*24+16+24)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match Yda(fun _=>None)ns_row with Some n=>n|None=>0 end.
Lemma Ylck {F}:@Yb1 F YA ns_row row_fee.
Proof. apply(YdY(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ylcl:N:=YA Ylch+(YA Ylch+row_fee)*33806089705.
Lemma Ylcm {F}:@Yb1 F YA Ylch Ylcl.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s Ylcg)as[[[a]| |]|];lia).
unfold Ylch in Run,W.
refine(N.le_trans _ _ _(Yos YA _ ns_row(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Ylck(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x Ylcg)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YD6 ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YI _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Ylcn(p:prog 64):bool:=match p with While(Cmp asm.Lower _(Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma Ylco:Ye1 Ylcn QG.entry_call=[Ylch].
Proof. vm_compute;reflexivity. Qed.
Print Ylcl.
End QdqX.
Module QdqY.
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
Import QaP QeQ Qay QbM Qao QT QN Qds QrN Qrl QjE Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yuq.
Import QnR Q8A QAg QcJq QdOs.
Definition Ylcp:N:=1000+100*YgD.
Theorem Ylcq F:@Yb1 F YA(Yh guestFn_count_tokens_in_data)Ylcp.
Proof.
refine(Yhy1[]40 _[strlit "p";strlit "n"]_(specs_nil)_).
intros vs w kx Sh Hx;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?],b as[[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold Ylcp,YgD in*;try solve[apply Hx;nums].
1:apply(Ye2(fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=YiW(w2n p)0(w2n c) /\a<=100+100*w2n c)); [eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;nums]|].
1:{ intros l w2 a(c&z& -> &Le&Co);pose proof(YkNq(w2n p)(w2n c)(Yi8 p)(N.lt_le_incl _ _(Yi8 c)));unfold YgD in*;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Yi8 n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=YiW(w2n p)0(w2n c+1))by(apply Yc6G;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End QdqY.
Module QdqZ.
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
Import QT QQ QaQ QJ QG QaT Qlc QbY QaF1 QiF Qab.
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
Import QG Qem QeN Qbe Qap Qa7 Qum Qab QbM QaP Qf0 QT QQ.
Import FrameIterationWork QJ.
Import Qds QeC Qhc Qfo QmY QjS Qfl QdKK QdJK QdJj QdJY QdOs QdOw Qcg QdpO QdOx.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdpP QG QdqU QdqX QdqY QdPb QdPO.
Definition Ylcr:=(strlit "count_tokens_in_data",Ylcp)::Ylca.
Definition Ylcs:=[(Ylcn,Ylcl)].
Definition Ylct:=YJX Ylcs(Yjj Ylcr)(Yh guestFn_calculate_intrinsic_cost).
Definition Ylcu:N:=Eval vm_compute in match Ylct with Some v=>v|None=>0 end.
Lemma Ylcv:Ylct=Some Ylcu.
Proof. vm_cast_no_check(eq_refl(Some Ylcu)). Qed.
Definition Ylcw:=Eval vm_compute in signing_step((strlit "calculate_intrinsic_cost",Ylcu)::Ylcr)(strlit "validate_transaction").
Lemma validated:signing_step((strlit "calculate_intrinsic_cost",Ylcu)::Ylcr)(strlit "validate_transaction")=Ylcw.
Proof. vm_cast_no_check(eq_refl Ylcw). Qed.
Theorem Ylcx {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(YaW q x)Ylca ->List.Forall(YaW q x)Ylcw.
Proof.
intros M R G.
assert(T:List.Forall(YaW q x)Ylcr).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _<- _.
exact(Ydr _ _ _ _(Ylcq F)). }
rewrite<-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YUx _ _ _ _(YBK _ _ Ylcr T)_ _ _ Ylcv).
unfold Ylcs;constructor;[|constructor].
intros p H;refine(YktA _ _ _ _ R _ _ _).
exact(YktF start _ _ _(proj1 M)Ylco(Ydr _ _ _ _ Ylcm)p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 Ylcw).
End QdqZ.
Module Qdqa.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ Qac Qak Qad QvP Qh5 Qaf.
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
Import Qsj QlT Qyj Qaw QFF QSB QvG QbL.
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
Import QG QQ QaM QcJ Qak QJ Qab Qaw Qac Qsj Q8z QJ3 QDo QvG QTO QeW.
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
Import Qby QaQ QdO QQ QG QJ Qaf Qae QaT Qat Qas Qab QU Qad Qac ProtectedGlobal Qaw QT QaM Qak QFu QET Qh5 SiteTracker QbX Qr5 QvP Qmv Qb3E QbY QIu QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QcGe QaX QWA QbYE Q4f QPM Qb1J Qcl Qcn QcR Qej QrC QWQ Q29 Qb2t Qb2q Qcy Qb6 QbL QTO Qfd QdOq QdOr QdOt Q8S Qj2 QdOu.
Open Scope N_scope.
  Import Qdpf Qdph Qdpi.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start YoR u ->0+1+1<=clock u ->Yn u array ->Ylan u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as(U0&P0).
destruct(Ycd _ _ _ U0 P0)as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(Yvd input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(Ylao input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,Ykpf m goal YFu YoR ->spine_slot m(strlit "nal")Y06=true ->m YoR=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,Ykpf m goal(YfK "al_keys")YwB ->spine_slot m(strlit "nkeys")YwB=true ->goal<>YwB ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YkpB covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yaa _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start YoR u ->Yn u array ->YhnI u array).
{ intros u array Ru Hp;apply(YkpC 2 start u array);refine(Rows0(Ycw 2 u)array(Yg3 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(Ykpg start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybxk start u YoR M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:Ylan u)by exact(Decoded(Ycw 2 u)array(Yg3 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold YoR in P0.
inversion P0;subst;[exfalso;unfold YoR in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ Y06 _|-_=>assert(Edge:child_run YoR u Y06(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold YoR;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybxh u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&Floor&Wide&Field).
exact(Ylap u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(Ykpg start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeX _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybxk start u YoR M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YN _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_limit).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(Yeku u t array Cu H Fit Nal Way)|unfold slot_limit;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(Yeky u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yzk _ _ _ _ _ _ Path Slot);exact Kc.
+destruct(Ybxk start t YwB M B eq_refl At)as(keys&Pk&Low&High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite<- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _=>refine(Ylal t(set_var(strlit "al_keys")v(set_locals(locals t)mid))keys _ Kc Sm(path_mapped _ _ _ _ M At)Pk Low High _)end.
eapply continuation_run;eauto.
Qed.
  Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Ykpt warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykpu(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Ykpt copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykpw(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u Ykps s ->q<>Ykps ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Ykpt Ykpn Ykps)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q Ykpv(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Ykpt warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykpx as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Ykpt copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykpy as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Ykpt Ykpn Ykps)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ykpz as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:YbZ QG.entry_call start warm_body row ->YbZ QG.entry_call start warm_loop(scan_cost(below(strlit "i")Ykpo)warm_body row(address_limit+1)).
Proof.
apply YkpF;[discriminate|exact(Ykq1)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold Ykpo in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Yceh(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold Ykpo;cbn[eval OPT_MMAP];pose proof(Ykq0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:YbZ QG.entry_call start Y1E row ->YbZ QG.entry_call start copy_loop(scan_cost(below(strlit "i")Ykpp)Y1E row address_limit).
Proof.
apply YkpF;[discriminate|exact(Ykq2)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yceh(strlit "nal")Y1E st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykq0 x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:YbZ QG.entry_call start Ykpr row ->YbZ QG.entry_call start Ykps(scan_cost(below(strlit "i")Ykpq)Ykpr row slot_room).
Proof.
apply YkpF;[discriminate|exact(Ykq3)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yceh(strlit "nkeys")Ykpr st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykq0 x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
End Loops.
End Qdqa.
Module Qdqb.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5 Qaf.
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
Import Qsj QlT Qyj QFF QaW QSB QvG.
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
Import QG QQ QaM QcJ QJ Qab Qsj Q8z QJ3 QDo QvG QeW.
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
Import Qby QaQ QdO QQ QG QJ Qaf QaT Qat Qas Qab QU ProtectedGlobal QT QaM QFu Qdk QET Qh5 SiteTracker QbX Qr5 QvP Qmv Qb3E QbY QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QbW QhI QfS QWx QiZ Qbg Qs9 QaP.
Import QaX QWA QPM Qb1J QdOr QdOt QaW QcT Qj2 QdOu.
Open Scope N_scope.
Import Qdqa QdPb QdU6 Q8A.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Local(strlit "tx")); (panLang.Const(n2w 256))])); (Panop Mul[(Var Local(strlit "j")); (panLang.Const(n2w 32))])])) (panLang.Const(n2w 1))) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 88)))panLang.Skip) (Assign Local(strlit "j") (Op asm.Add[(Var Local(strlit "j")); (panLang.Const(n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition Ylcy:=While(below(strlit "j")nb_exp)blob_row.
Definition Ylcz(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(If _(panLang.Raise _ _)_)_)=>bool_decide(n=strlit "nb")|_=>false end.
Definition Yld0:=Eval vm_compute in List.hd panLang.Skip(Ye1(heads Ylcz)QG.entry_call).
Definition Yld1:=Dec(strlit "j")One(panLang.Const(n2w 0))Yld0.
Definition Yld2(p:prog 64):bool:=match p with Dec _ _ _ a=>heads Ylcz a|_=>false end.
Definition Yld3:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 6))nb_exp) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 87)))panLang.Skip.
Definition Yld4:=Seq Yld3 Yld1.
Lemma Yld5: (forallb(Yrq Ylcz Ymx)(functions guestAst)=true/\Ye1(YjT Ylcz)QG.entry_call=[Yld0;Ylcy]) /\ Yq5(heads Ylcz)Yld1/\Ylcz Ylcy=true/\Ye1 Ylcz QG.entry_call=[Ylcy] /\Yq5 Yld2 Yld4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(Yld3,x)=(None,y) ->exists n,Ya y(strlit "nb")n/\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y(fun m Z=>False_rect _(raise_ends _ _ _ _ Z))E)as(-> &w&G&H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _(H N))).
subst w;unfold nb_exp in G;cbn[eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(YkNu(n2w 6)n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma Yld6 q u s:reached QG.entry_call start q u ->child_run q u Ylcy s ->q<>Ylcy ->Ya s(strlit "j") (n2w 0) /\exists n,Ya s(strlit "nb")n/\w2n n<=6.
Proof.
intros Ru Edge No.
destruct Yld5 as((D&Only) &Par&Hit&_&Guard).
pose proof(Ykpl Ylcz u s q _ D(YN _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc7 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold Yld0 in Edge;inversion Edge;subst;reflexivity).
destruct(YkM _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
destruct(YkM _ _ _ _ _ Guard(proj1 M)Rx eq_refl)as(y&Ry&Body).
assert(L:exists n,Ya x(strlit "nb")n/\ w2n n<=6).
{ unfold Yld4 in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n&B&Bound).
unfold Yld1 in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;split;[apply YaS|].
exists n;split;[apply Yat;[discriminate|exact B]|exact Bound].
Qed.
Theorem Yld7 row:YbZ QG.entry_call start blob_row row ->YbZ QG.entry_call start Ylcy(scan_cost(below(strlit "j")nb_exp)blob_row row 6).
Proof.
change Ylcy with(While(below(strlit "j")nb_exp)blob_row).
apply YkpF;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Yceh(strlit "nb")blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(Yld6 q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End Qdqb.
Module Qdqc.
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
Import QG Qem QeN Qbe Qap Qa7 Qum Qab QbM QaP Qf0 Qbn Qao QT QQ.
Import FrameIterationWork QJ.
Import Qds QeC Qhc Qfo QmY QjS Qfl Qa8 QdKK QdJK QdJj QdJY QdOs QdOw Qcg QdpO QdOx.
Open Scope N_scope. Open Scope hol_string_scope.
Import QG QdqX QdPb QdPO Qdqb QdqZ Qbn Qao Qa8 Qj2.
Definition row_fee:=Eval vm_compute in match Yda(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Yb1 F YA blob_row row_fee.
Proof. apply(YdY(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(Ylcz,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Definition check_quote:=YJX check_marks(Yjj Ylcw)(Yh guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::Ylcw.
Theorem check_ok {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(YaW q x)Ylcw ->List.Forall(YaW q x)check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YUx _ _ _ _(YBK _ _ Ylcw G)_ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(YktA _ _ _ _ R _ _ _).
destruct Yld5 as(_&_&_&Only&_).
exact(YktF start _ _ _(proj1 M)Only(Yld7 start M _(Ydr _ _ _ _ row_work))p H).
Qed.
Print check_price.
End Qdqc.
Module Qdqd.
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
Import Qgr QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl QaP QbM.
Import QJ.
Import QeC FrameIterationWork.
Import Qhf Qcg.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbe QT Qap Qa7 Qum QbM Qab.
Import Qds Qfo Qcg QF2 QdjX QpU.
Import QI1.
Import panSem.
Import panProps.
Import QT QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import words alignment.
Import QaP QeQ QbM QT Qds QeC Qm0 QGO QFy Qhc QGt Qfo Qcg Qvu QJ.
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
Import Qjv QBv Qwa QT Qkz QeG Qa3 QaQ QdH QFO QAv QAZ QfW Qee.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import QmN.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qgr QeW QcJ QaH.
Import QJ FrameIterationWork.
Import QaP Qzk Qfl Qa2 Qdx Qcg.
Import QGP QeW QKA QdjX.
Import QKB Qt1 Qhc QmY.
Import Base.
Import QT Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1 QiA QlQ Qdjk.
Import Qdjl.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjm QdOu.
Definition Yld8:=YfW lean_rate(op_rows[])op_loops[]200 tab_names[(strlit "htab_grow",([top],0))].
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Local Opaque Yld8.
End Price.
End Qdqd.
Module Qdqe.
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
End Qdqe.
Module Qdqf.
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
Import Qlf Qat Qa9 QaQ QaM QJ Qab QvP Qh5.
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
Import QN QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG Qlf QqB QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Qby QGI QaQ QdO QN QJ QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9I Q9J QET Qh5 QqO Q2a Q8p Qb39 Qb3J Q6A SiteTracker QbX Qb3K Qb3L Qb3O QXX QcFO Q9O Qr5 QvP Qyp Qlf Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J QcGy QcGR QqB QcGO QcGQ Qavb Qavn Qa9 QhA Qdc QhI QfS QcFG QbXw QcGi QcIA QcFK QcFy QWx QiZ QcGX Qs9 Qao QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdOu QdOv QdOt QdOy Qcg Qff QdPO Qfl QbY QdPb QdSd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Deep.
  Variables(mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote(p:prog 64):option N:=if mark p then Some(price p)else if has_loop p then match p with|Seq a b=>plus(Some 1) (plus(deep_quote a) (deep_quote b)) |If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(YA p+N.max x y)|_,_=>None end|Dec _ _ _ b=>plus(Some(YA p)) (deep_quote b) |DecCall key sh f args b=>plus(Some(YA p)) (plus(match YkUu prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b)) |_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Hypothesis Yl8D:forall p,mark p=true ->Ybt C root start p(price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->Ybt C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as<-by(destruct p;cbn[deep_quote]in Q;rewrite Mk in Q;injection Q as<-;reflexivity);exact(Yl8D p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel p n _);destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn[deep_quote]in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply plus_some in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->);exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-.
exact(paid_if C _ _ _ _ _ _ _(IH _ _ Qa) (IH _ _ Qb)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUt C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qvu.YkUx C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Deep.
End Qdqf.
Module Qdqg.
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
Import QT QN QJ QbY QQ Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QN QJ QQ QbU Qow QOD QaQ Qcy Qha Qef Qcv QhA Qkb Qad Qae QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG Qae.
Import HostMemory.
Import QaQ Qcv Qab QbU Qad QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaR Qa0 QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s QJG Qa9 Qae QaL QrC QPV QXS Qcz Qet.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV QJG QaL Qad QdPy QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdB QdTj QdPz Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152/\ room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(Ycw c sys)(Ycw c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yn sys h ->w2n h<=w2n tx) ->Yb7 b tx ->Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YA2 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_).
change(Yan b tx 16(Yo r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yo r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,YoG,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkMx start lower ->forall sys inc(b:S),reached QG.entry_call start Yae sys ->reached Yae sys YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_taken sys b).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(Ycw 1 sys)(Ycw 1 inc)(Ycw 1 b) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ Route) (Yg3 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End Qdqg.
Module Qdqh.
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
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg Qac QdPt QdKs QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qcl Qcn QcR Quc.
Import IRPreSettled Qdgh.
Import QCZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition counted_price m tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((YA account_loop+(YA account_loop+account_row_price)*m)+tail))))).
Local Opaque YbX Ybf source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 16 acc ->Yan s acc 24 m -> (forall z,reached YhQ s Ybf z ->mapped z ->has_heap z ->YdR C z Ybf tail) ->YdR C s YhQ(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YhQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YA YhQ)with(YA(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YKn in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkvL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YA YLS)with(YA(Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YLq z _ acc m c Az Cz Vc)as ->.
rewrite YkvK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YWJ C u _ _ _(count_rounds C YhQ s u(strlit "i")(strlit "cap")YbX account_row_price m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yri C _ _ _ _ YkvJ(Ydr _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Ybf)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition Yld9:N:=Eval vm_compute in counted_price 0 scan_base.
Definition YldA:N:=Eval vm_compute in scan_byte+(YA account_loop+account_row_price)/120+1.
Eval vm_compute in(Yld9,YldA,scan_byte).
Lemma counted_low m d:120*m<=d ->counted_price m(scan_base+scan_byte*d)<=Yld9+YldA*d.
Proof.
intro H.
assert(U:YA account_loop+account_row_price<=(YldA-scan_byte)*120)by(vm_compute;discriminate).
assert(V:scan_byte<=YldA)by(vm_compute;discriminate).
change Yld9 with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YA account_loop+account_row_price)YldA scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
  End Facts.
End Qdqh.
Module Qdqi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qaf Qav Qak QeN QNZ Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import QdWy Qac Qet Qff Qad.
Theorem YldB {F} (s z t:state 64 F)r:mapped s ->reached Yae s YhQ z ->evaluate(Yae,s)=(r,t) ->resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok YhQ=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YoG;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached Yae s p u ->absent p=false ->follows_scan p=true/\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 Yl9g)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(Yy5 tail_mark YqY(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yl9h _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R eq_refl)as[_(a&w&Ev&G&K)].
destruct(YdS _ _ _ _ BuilderFloor(path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End Qdqi.
Module Qdqj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ QJ Qak QeN QNZ Qab Q3l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPw Qcz Qcg.
Import Lia.
Import QdWy QrC Qdqi.
Lemma YldC {F} rate price byte(s:state 64 F):mapped s ->has_heap s ->floor_ok Yae=true -> (forall d,(forall z,reached Yae(Ycw 1 s)Ybf z ->room s<=room z+d) -> (forall z,reached Yae(Ycw 1 s)YhQ z ->room s<=room z+d) ->YdR rate s Yae(price+byte*d)) ->YdR(rate+byte)s Yae price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(YdS _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached Yae(Ycw 1 s)Ybf z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(Yl9i(Ycw 1 s)z(Ycw 1 t)r M R(YHf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached Yae(Ycw 1 s)YhQ z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(YldB(Ycw 1 s)z(Ycw 1 t)r M R(YHf 1 _ _ _ _ E Nt)Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia)ltac:(intros;lia)r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in*;rewrite Good in B|-*;nia.
Qed.
End Qdqj.
Module Qdqk.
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
Import QT QN QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qcl Qcn QcR Quc.
Import IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
  End Facts.
End Qdqk.
Module Qdql.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl QhS Quc Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QaM QQ QbF Qac QJ QN QG Qak QUY Qhv Qsj QA2 QlT Qyj QC6 QY QGg QFF QfA Qyp QeN QaT Qat Q3l QBf Q7s Qgc QdPw QXS QdgT.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg Qac QdPt QXS QdTj Qcz QhT Q8E.
Import QdWs IRPreSettled Qdgf Qdgg.
Import words alignment.
Import QQ.
Import Qao QT.
Import option.
Import QN QT.
Import QQ Qao Qbx FrameIterationWork QY QJ Qak.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qcl Qcn Qfl Qcz Qcg Qvu QbM QdKt Qgc QAf.
Import QpK QhT QdWr Qwc QvJ.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import Qbx.
Import QdgT QdgZ QdVb QdVa Qdgj Qdgk Q83 Qdgf IRPreSettled Qdgh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qdgl QdjK.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->settled Ybf z witness_rate lean_extra Yg6 lean_price).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(transaction_entries Ycn Yei)(Yab _ _ YkOD ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:YaW QG.entry_call(set_clock k s0)YYI).
{ intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl69 Ybf z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yg6 _ Q).
- intros p n Qp;exact(YlS _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YlS _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YtO ->floor_ok q=true ->(forall y,reached Ybf z q y ->calm y q b) ->settled Ybf z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlQe q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled Ybf z q n b In Qq(YlS _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YtO)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YtO)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YtO)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
  Definition low_scan_byte:N:=Eval vm_compute in(YA outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YA outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlQW(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlQW 0 0).
rewrite N.mul_assoc;unfold YlQW;rewrite N.mul_0_r.
revert H;generalize((YA outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 economical_price ->normal_paid C Ybf z Yg6 lean_price ->YdR C z Ybf(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(YWJ C z _ _ _(tail_rows C z(economical_price+row_cost lean_price 1747626)tx out m M H(YlQZ C economical_price Ybf z lean_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qdql.
Module Qdqm.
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
Import QT Qao QN QbM Qay.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qj2 QJ QY QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QNZ Qcg QdPt QdKs QdPw.
Import HostMemory.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qcl Qcn QcR Quc Qak Qaf QdPx QdPy QdTk QvJ Qcz.
Import QdWs IRPreSettled Qdgi Qdgh.
Import QCZ Qdqg Qdqh QdjK Qdql.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Opaque YbX Ybf source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in Qdql.low_scan_byte+(YA account_loop+account_row_price)/120+1.
Eval vm_compute in(low_builder,low_both,Qdql.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+Qdql.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YA account_loop+account_row_price<=(low_both-Qdql.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:Qdql.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YA account_loop+account_row_price)low_both Qdql.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yae sys ->forall d,(forall z,reached Yae sys YhQ z ->room sys<=room z+d) -> (forall z,reached Yae sys Ybf z ->room sys<=room z+d) ->Ybt lean_builder_rate Yae sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(transaction_taken Ycn Yei) (Yab _ _(YkvQ Ycn Yei)(Yab _ _(transaction_delta Ycn Yei) (Yab _ _ economical_rate(covered_low_row Ycn Yei))))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yae sys YhQ s)in At;change(YdR lean_builder_rate s YhQ(low_builder+low_both*d)).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yj b))in Took;rewrite<-Fs in Took;change(room(Yj s))with(room s)in Took.
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yan(Yj b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yan(Yj b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(YWJ lean_builder_rate s YhQ _ _(builder_counted lean_builder_rate s(scan_base+Qdql.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YGH witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YlS _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
  End Facts.
End Qdqm.
Module Qdqn.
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
Import QN QT QaQ QJ QG QaT Qlc QbY Qnx QaF1 QiF Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qiv QaM Qdc QdJa.
Definition warm_site(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new") |_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site[] (Ydv false)with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma YldD {F} mark p target:prefix_target mark[]p=Some target ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YPp(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+exact(IHp2 Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail).
Qed.
End Qdqn.
Module Qdqo.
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
Import QN QT QQ QaQ Qae QJ Qaf QY QG QaS QaT Qce Qaq QbH Qav Qmo Qlc Qf7 QbY Qcc Qfd Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdD Qqp QdJa Qdqn QiZ Qe3.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new") |_=>false end.
Lemma hot_tables:forallb(YaD hot Ynx)(functions guestAst)=true/\ forallb(YaD hot Ykd)(functions guestAst)=true/\ excludes_site hot Ykd YgO=true/\ forallb(YaD hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->prefix_target hot[]p=Some q ->hot q=true ->reached QG.entry_call start p s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YldD _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaJ low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE p s low 0).
{ apply(YbeH p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA p s lower(YlB low)C(Y33 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(YbeA p s 0(YlB low)C(Y33 p s low C NoInit 0 Saved)hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaJ low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:YZ u).
{ refine(Yld hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yn u ptr)in Ptr.
assert(hp=ptr)by(unfold Yn in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
End Qdqo.
Module Qdqp.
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
Import QN QT Qax QQ QaQ QJ Qcq QaT Qlc QbY QaF1 QiF Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdJa.
Definition binding k n half q:=DecCall k One(strlit "htab_new")(YI6 n half)q.
Lemma YldE {F} root(start s t:state 64 F)k n stride half q ret h:YboD n stride half=true ->mapped s ->heap_at s h ->reached root start(binding k n half q)s ->evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+Yaw stride half<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in*.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
cbn[YI6 extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkVC in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkVB en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qdqp.
Module Qdqq.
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
Import QN QT QQ QaQ Qad Qae QJ Qaf QG QaT Qlc Qcw QbY Qnx Qac QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdJa Qdqn QiZ Qdqo Qdqp.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start(Ydv false)s ->heap_at s h ->evaluate(Ydv false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yn t ptr/\ w2n h+5968<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydv false)s t h ret warm_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YldE _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YldE _ _ c tc(strlit "ak")52 56 8 key_rest ret hc ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yie key_rest d td(w2n hd)ret(YN _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yn;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(Yaw 24 32)with 4248 in Lb;change(Yaw 56 8)with 1720 in Ld;lia.
Qed.
End Qdqq.
Module Qdqr.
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
Import QN QT QQ QaQ Qad Qae QJ QY QG Qbj QaT QaB Qlc Qcw QbY Qak Qnx Qac Qar QdJZ QaF1 QiF Qay Qao Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJa Qdqq.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yae s ->mapped s ->YaH s h fp sp ->YbD h fp sp ->evaluate(Yae,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+row_bytes<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc4.fresh_tx_call(Ydv false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG Qc4.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Ydh s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVK in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVL en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVA fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdC st ->evaluate(YdC,st)=(None,u) ->sourceBase<=YUh st/\YUh st+row_bytes<=YUh u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVJ start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yn st h)in Ph.
destruct(Yaz YA YdC st)as(k&W).
destruct(YaiA st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
destruct(Yie(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkV9 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVM _ _ Ph),(YkVM _ _ Hu);split;[exact Low|lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YUh s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YUh s ->YUh s+row_bytes<=YUh u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YUh u)1 27968)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qdqr.
Module Qdqs.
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
Import QN QT QQ QaQ Qad QJ QG QaT Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qay Qao Qab Qai Qlv.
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
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qai Qem Qgc QeN Qcn Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qai Qem Qgc QeN Qcn QMv QdJG QdJH QcR Qfl QaP QbM QdJa Qcz Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qff Qad Qdqr.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC b ->YbZ QG.entry_call start Yeb(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdC u ->has_heap u).
{ intros u Ru;destruct(YkVJ start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yam tx_guard s)eqn:En.
2:{ change Yeb with(While tx_guard YdC)in Work;rewrite YaO in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Entry:has_heap s/\ room s<=251658241).
{ unfold Yam in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start YdC(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(YkVJ start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(Ytr s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard YdC(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YD6 YdC eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YA(While tx_guard YdC))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:Yyx C YdC b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End Qdqs.
Module Qdqt.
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
Import QN QT QQ QaQ Qad QJ QG QaT QaB Qlc QbY Qcc Qar QaF1 QiF Qao Qab Qai Qlv.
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
Import QN QT QG QQ QJ Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcz Qcg Qar.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad Qdqr Qb8 QaB.
Theorem YldF {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaM u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ eapply(Yld(Ylo "process_unchecked_system_transaction")start u YaM 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(Ytr u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC b ->Ybt C QG.entry_call start Yeb(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdC(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&Heap); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YD6 YdC eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YA(While tx_guard YdC))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End Qdqt.
Module Qdqu.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcN Qac QhI QaI QbY Qd5 Qb8 QhY QdK Qab Qcd Qaz QhJ QaZY QeP QaZb QaE.
Definition journal_output_regions key log bo arr b n:=YLt key bo arr b n \/ (b=log/\n=YP).
Import QkP.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall st,reached QG.entry_call start YaM st ->YaJ 2717909712(globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycxl input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycu9 Yk2 Yof b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YK3 first hdr bo)by(change(YK3(Yj first)hdr bo);rewrite Frame;exact Layout).
assert(O:YpS first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(YpS(Yj first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ym5 input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:YcO first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycxs input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yas _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(YeT start st b(proj1 M)Seen Visit)as ->.
change(YaJ 2717909712(globals(Yj b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End Qdqu.
Module Qdqv.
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
Import QdSo Qb8 QbY Qbd QaW Qav QdC Qfm Qdc QY QG QN QT QJ Qaf QQ QaS Qai QPJ Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdqu Qd5 QcIL QiJ.
Definition YldG(p:prog 64):=match p with While _(DecCall _ _ f _(Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition YldH f:=YcdB f&&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry YK1 YldG anywhere)(functions guestAst)=true/\ YfA YK1 YldG anywhere QG.entry_call=true/\YfA YK1 YldG anywhere Yeb=false/\ forallb(YaD YldG Qdc.writer_family)(functions guestAst)=true/\ YFd YaM=true/\ forallb(YaD YldG YldH)(functions guestAst)=true/\excludes_site YldG YldH YjF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YldI input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yeb s ->YaJ 2717909712(globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfu _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc7 YK1 _ _ _ _ C R Mark)as Z;rewrite Yl2I in Z;destruct Z as[<-|[]].
pose proof(YN _ _ C _ _ R)as Cb.
refine(Yqf YldG YaM b s Yeb 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaR _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(YjF,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(Y1P b _ Yk2 Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
refine(journal_floor input ctxt s0 k _ 0 D _(N.le_0_l _)U P b R).
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End Qdqv.
Module Qdqw.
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
Import QN QT QG QQ QJ Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdqv QdJa Qdqr.
Definition YldJ b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC b ->Ybt C QG.entry_call start Yeb(4+YldJ b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdC(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0)as(X&Heap); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YD6 YdC eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YA(While tx_guard YdC))with 4 in X.
destruct(YldI input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(YkVM s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold YldJ;nia|exact Heap].
Qed.
End Qdqw.
Module Qdqx.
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
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qzm.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Import Qcg.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YA p s=Some k ->k<=b+C*room s.
Lemma paid_dec root(start:state 64 F)key sh e q n:finish_paid root start q n ->finish_paid root start(Dec key sh e q) (YA(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaO in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(Yaz YA q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:Ybt C root start p a ->finish_paid root start q b ->finish_paid root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
pose proof(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End Qdqx.
Module Qdqy.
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
Import QaP QeQ Qay QbM Qao QT QN QQ Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY Qq4 QJ Qhj Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPq QkT QG QdSf QdSn QdSo Qdo7.
  Import Qdo8 Qcg QbY Qb8 Qfl Qdo9 QdPc.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YA p+(a+0))else if bool_decide(f=request_name)then Some(YA p+(d+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>Yix 1(Yn4(Some b)(pool c a b d j q)) |Datatypes.S j,Seq l q=>Yix 1(Yn4(item c a d l)(pool c a b d j q)) |Datatypes.S j,Dec _ _ _ q=>Yix(YA p)(pool c a b d j q) |_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:YbZ QG.entry_call start YwW bloom_call_price.
Hypothesis Calls:Yanx QG.entry_call start c.
Hypothesis Sys:Ybt C QG.entry_call start Yww a.
Hypothesis Req:Ybt C QG.entry_call start request_program d.
Hypothesis Tx:Ybt C QG.entry_call start Yeb b.
Definition enough p v:=forall n,v=Some n ->Ybt C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Yri;[exact Fl|exact(YlYP start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yww,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qdqx.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qdqx.finish_paid C QG.entry_call start Qdeo.YHG last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(Yix 1(Yn4 x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qdqx.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qdqx.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yeb q)(pool c a b d(Datatypes.S j) (Seq Yeb q)).
Proof. intro Q;refine(seq_ok Yeb q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qdeo.YHG(pool c a b d O Qdeo.YHG).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaM(pool c a b d 15%nat YaM).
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
exact end_done.
Qed.
End Block.
End Tail.
End Qdqy.
Module Qdqz.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qao QbX QvA Quz QaL3 QaOn Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOl QaL5 QaZ.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTx QaTz QaTl QaTk QfN QaOw QaUq.
Local Opaque guestAst.
Import Qday QbM Qay.
Definition row_tail:=match YhA with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoT row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(YhA,row)=(None,t) ->exists st done_,child_run YhA row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\ forall j,source_work YA indexed_set_call st=Some j ->j<=YA indexed_set_call+setter_fee a.
Theorem priced_rows_via_setter input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @setter_returns_at Ycgd _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YA p st=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(YkD _ _ _ _ Step)),Call in W.
destruct(Yaz YA setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(Yix(YA indexed_set_call)(Yn4(source_work YA setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YA indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YA indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qdqz.
Module Qdr0.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qay QbM QaP.
Open Scope N_scope.
  Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price last(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut -> (forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>last end) /\ match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=last+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(Yaz charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- YaO,J in W.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);destruct(Yaz charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qdr0.
Module Qdr1.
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
Import QN QT QQ QaQ QJ QaT Qlc QbY Qar QaF1 QiF Qay Qao Qab Qlv.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Quz QdZg QdZi QJ QdaW Qaht Qar Qdr0.
Definition YldK {F} root(start:state 64 F)b:=forall s u v j,reached root start ridge s ->mapped s ->YZ s ->YdYN start s ->eval s(fst YanJ)=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(YhA,dec_clock s)=(None,u) ->source_work YA YhA(dec_clock s)=Some j ->j<=b.
Theorem ridge_return_budget {F} root(start:state 64 F)b last:YldK root start b ->(forall s,reached root start ridge s->YZ s/\YdYN start s)->YbZ root start YhA last ->let g:=fst YanJ in let c:=YA(While g YhA)in YbZ root start(While g YhA) (last+c+(c+b)*(1+10485760)).
Proof.
intros Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YA g YhA(fun st k=>mapped st/\ reached root start(While g YhA)st/\ k=rank st)b last); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YhA(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YD6 YhA eq_refl _ _ B).
- destruct(Limit st At)as[Arena Live];split;[intros j;exact(Cheap st u v j At Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlFF start st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,balance;lia.
Qed.
End Qdr1.
Module Qdr2.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qao QbX Quz QFS QaL3 QG.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qak.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaKz.
Local Opaque guestAst.
Import Qday QbM Qay Qdqz Qdr1 QaJM QFS QdZi QdaW QcQ.
Definition row_fee a:=YA YhA+(YcAR+(1+((YA indexed_set_call+setter_fee a)+10))).
Lemma continuing_cost {F} (start:state 64 F)a:mapped start ->base_addr start=n2w sourceBase ->priced_rows start a ->YldK QG.entry_call start(row_fee a).
Proof.
intros M Base Prices s u v j At Map Arena(h&arr&n&H&Tree&Arr&Nn&Small&Space&Values&Order)G Nz Tick B W.
assert(Seen:reached QG.entry_call start YhA(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct(lower_true s(strlit "i") (Var Local(strlit "n"))v G Nz)as(i&upper&I&U&Lt).
change(Ya s(strlit "n")upper)in U;unfold Ya in U;rewrite Nn in U;injection U as<-.
change(2^32)with 4294967296 in Small.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n i)))by(now rewrite n2w_w2n).
destruct(YcIS start(dec_clock s)YhA M Base eq_refl Seen)as(key&K&Kr&_).
destruct(Prices(dec_clock s)u h arr n(w2n i)Seen H Tree Arr Nn Iw Lt Small Space Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(st&done_&Bind&Step&Pay).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Clock) &Run& ->).
let p:=eval hnf in YhA in change(source_work YA p(dec_clock s)=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Clock),Run in W.
assert(D:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ Seen)D Look)as ->.
lazymatch type of Run with evaluate(_,?y)=_=>destruct(Yaz YA Y01 y)as[x X];pose proof(YcAS y _ _ x Map Run ltac:(discriminate)X)as Cost end.
rewrite X in W.
lazymatch type of Step with evaluate(_,?ms)=_=>set(mid:=ms)in*end.
destruct(Yaz YA indexed_set_call mid)as[b P];specialize(Pay b P).
unfold row_fee;destruct(_&&_)%bool in W.
- change(Yix(YA YhA)(Yn4(Some x)(source_work YA row_tail mid))=Some j)in W.
let p:=eval hnf in row_tail in change(Yix(YA YhA)(Yn4(Some x)(source_work YA p mid))=Some j)in W.
rewrite YaO in W;cbn[work_layer]in W.
let p:=eval hnf in indexed_set_call in change(evaluate(p,mid)=(None,done_))in Step;change(source_work YA p mid=Some b)in P.
rewrite Step in W;rewrite YaO in P;cbn[work_layer]in P;rewrite P in W.
change(Some(YA YhA+(x+(1+(b+4))))=Some j)in W.
assert(Eq:YA YhA+(x+(1+(b+4)))=j)by congruence;rewrite<-Eq;lia.
- change(Some(YA YhA+(x+0))=Some j)in W.
assert(Eq:YA YhA+(x+0)=j)by congruence;rewrite<-Eq;lia.
Qed.
End Qdr2.
Module Qdr3.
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
Import QN QT QQ QaQ QJ QG QaT Qlc QbY Qar QaF1 QiF Qao Qab Qlv.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Quz QdZg QdZh QdZi QJ QdaW Qaht Qar Qdr0 Qdr1.
Theorem ridge_return_budget {F} root(start:state 64 F)b last limit(origin:state 64 F):(forall s,reached root start ridge s->blocks s<=limit) ->YldK QG.entry_call origin b ->(forall s,reached root start ridge s->YZ s/\YdYN origin s/\ reached QG.entry_call origin ridge s)->YbZ root start YhA last ->let g:=fst YanJ in let c:=YA(While g YhA)in YbZ root start(While g YhA) (last+c+(c+b)*(1+limit)).
Proof.
intros Cap Cheap Limit Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+balance st).
assert(Bound:h<=last+c+(c+b)*rank s).
{ eapply(ranked_last_work YA g YhA(fun st k=>mapped st/\ reached root start(While g YhA)st/\ k=rank st)b last); [|exact(conj M(conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u[Map[At ->]]G nz clk B nt.
assert(Row:reached root start YhA(dec_clock st))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try solve[split;[intros j;exact(Price(dec_clock st)_ u j Row Map B nt)|unfold rank;lia]].
- exfalso;exact(YD6 YhA eq_refl _ _ B).
- destruct(Limit st At)as[Arena[Live Global]];split;[intros j;exact(Cheap st u v j Global Map Arena Live G nz clk B)|].
exists(rank u);split;[|split;[exact(YI _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with(w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
apply N.add_lt_mono_l;exact(YlFF origin st u v Map Arena Live G nz B). }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
pose proof(Cap _ Reached);unfold rank,balance;lia.
Qed.
End Qdr3.
Module Qdr4.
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
Import QT Qa8 Qao QN QbA QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Quz Qsx QwD Qaht Qar QdZi QdZh Qdr1 Qdr3.
Section VariableRoom.
Variable limit:N.
Definition ridge_extra row last(g:exp 64)(body:prog 64):=Some(last+(YA(While g body)+row)*(1+limit)).
Definition ridge_work(update digest cheap:N):=(127+4*(1+limit))+(1+limit)*cheap+(340+update)+digest.
Lemma ridge_reflects update digest cheap:normal_quote_using(ridge_extra cheap(340+update))(Y4s update digest)(Yh guestFn_build_mpt_indexed)=Some(ridge_work update digest cheap).
Proof.
unfold Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[ridge_extra Yix Yn4 YyZ option_map].
f_equal;repeat match goal with|-context[YA ?p]=>let n:=eval vm_compute in(YA p)in change(YA p)with n end;unfold ridge_work;nia.
Qed.
Lemma ridge_loop {F} root(start:state 64 F)b last:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->YldK QG.entry_call origin b -> (forall s,reached root start ridge s->YZ s/\YdYN origin s/\ reached QG.entry_call origin ridge s)->YbZ root start YhA last ->reached_loops root start(ridge_extra b last)(Yh guestFn_build_mpt_indexed).
Proof.
intros origin Cap Cheap Lim Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold ridge_extra in H;injection H as<-;rewrite N.add_assoc,(N.add_comm _ last);exact(ridge_return_budget root start b last limit origin Cap Cheap Lim Row).
Qed.
Local Opaque YhA Y4s ridge_extra YanM guestFn_build_mpt_indexed.
Theorem ridge_trie_budget {F} root(start:state 64 F)update digest cheap:forall origin:state 64 F,(forall s,reached root start ridge s->blocks s<=limit) ->YldK QG.entry_call origin cheap -> (forall s,reached root start ridge s->YZ s/\YdYN origin s/\ reached QG.entry_call origin ridge s)->YbZ root start(Yh guestFn_mpt_set)update ->YbZ root start(Yh guestFn_mpt_root)digest ->YbZ root start(Yh guestFn_build_mpt_indexed)(ridge_work update digest cheap).
Proof.
intros origin Cap Cheap Lim U R;pose proof(YcAT _ _ _ _ U R)as Env.
apply(YUL root start(ridge_extra cheap(340+update))(Y4s update digest)Env); [apply(ridge_loop _ _ _ _ origin Cap);[exact Cheap|exact Lim|];exact(YMu root start _ _ Env YhA _(YSG _) (YcAW update digest))|exact(ridge_reflects update digest cheap)].
Qed.
End VariableRoom.
End Qdr4.
Module Qdr5.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t QbY QJ Qhj Qcl Qcn Qfl QdPp QdKK QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw Qcy Qb6 QcR QdaY QdaZ Qdax Qdao Qday QaTw.
  Definition nibble_price:N:=Eval vm_compute in Qdaq.key_fee.
Theorem nibble_budget:YjL(Yh guestFn_mpt_nibble_key)nibble_price.
Proof.
refine(Ya8 _ _ _ Ycn).
intros input ctxt s0 k Facts;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_&_).
exact(Qdaz.YlGH _ M).
Qed.
Definition indexed_fee:=Eval vm_compute in setter_fee nibble_price.
Print indexed_fee.
Theorem covered_setter_returns:covered_starts(fun _ _ s0 k=> @setter_returns_at Ycgd _(set_clock k s0)nibble_price).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)nibble_budget)).
intros input ctxt s0 k((D&Facts)&Nib).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
refine(price_setter _ _ M(setter_internal_price _ M B _)Nib).
intros st At;exact(YlG3 _ _ 0 M B Un P(N.le_0_l _)At).
Qed.
End Qdr5.
Module Qdr6.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIw.
Import alignment.
Import Parameters SourceSemantics.
Import QgL QAr QaQ Qsr QaKS QaCq QcB QaSw.
  Definition YldL:N:=251657520.
Lemma YldM n:n<=YldL ->n<=heapEnd.
Proof. intro H;eapply N.le_trans;[exact H|vm_compute;discriminate]. Qed.
Definition indexed_cache_nodes(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n/\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->aligned 3 n/\ordinaryDomain(n+n2w 16)%w/\w2n(theWord(m(n+n2w 16)%w))<=YldL|}.
intros m m' W H n In;destruct(H n In)as(Al&D&Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Theorem indexed_branch_input {F}(s:state 64 F)h hp kinds live node:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->holds(YTG h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->Ylm(memory s)node i<>node) ->Yb5 s YcZ YcY YG ->YbKn s node hp YcZ YcY.
Proof.
intros M Low Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YET]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\Yni h(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=Yc6(kinds c) /\w2n c+Yc6(kinds c)<=w2n hp/\w2n h+16<=w2n c)by(intros c H;auto using YkQ).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[Yc6]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcEC s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&VL&VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact(YldM _ Len)|]]]]].
intros Pos;destruct(Value Pos)as(_&_&VH);left;lia.
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybez;lia].
Qed.
End Qdr6.
Module Qdr7.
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
Import QN QT QQ Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIw.
Import alignment.
Import Parameters SourceSemantics.
Import QaSw QAr QaQ Qa90 QaDM QcB QHE Qdr6 QaSx.
Theorem indexed_extension_input {F}(s:state 64 F)(h hp:word64)kinds live node child:mapped s ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->(forall n,live n ->w2n h+16<=w2n n) ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->Yb5 s YcZ YcY YG ->YbKg s node hp YcZ YcY.
Proof.
intros M Low Cap High(Fit&Apart)Graph Cache In K Ptr Non Ne(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edge);rewrite K in Tag,Edge;cbn[YET]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al&_);destruct(Cache child Ic)as(_&Dom&Tight);pose proof(YldM _ Tight)as Len;clear Tight.
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[Yc6]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(YkQ(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(YbiN s node child hp YcZ YcY).
- unfold YbiM;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply Y7L.
+rewrite Yq by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Low;lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Cap;lia.
+apply aligned_iff;rewrite Yq by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End Qdr7.
Module Qdr8.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIw.
Import alignment.
Import Parameters.
Import QaSw QaSx QaSy QgL QAr QaQ QcB QRE Qtr Qdr6 Qdr7 QaSz.
Definition indexed_node_data {F}(s:state 64 F)h live kinds:=holds(YTG h kinds live)(memory s) /\holds(indexed_cache_nodes live)(memory s) /\YcfE s live kinds.
Theorem indexed_node_begin {F}(s:state 64 F)h hp live kinds node:mapped s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n YG<=w2n h ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG ->Y64 s node hp.
Proof.
intros M Pool(V&Cache&Edges)In Low Cap Layout;destruct Pool as(o&d&sec&Heap&_&_&Room&_&_&High&_&Blocks&Graph&_).
pose proof(Edges node In)as E;destruct(kinds node)eqn:K.
- contradiction.
- left;exact(YceM s h hp live kinds node M Blocks ltac:(lia)Graph V In K).
- right;exists YcZ,YcY;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yc6]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(YcfD s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(indexed_extension_input s h hp kinds live node c M Low Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists YcZ,YcY;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Yc6]in Size;lia.
+exact(indexed_branch_input s h hp kinds live node M Low Cap High Blocks Graph V Cache In K E Layout).
Qed.
End Qdr8.
Module Qdr9.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIw.
Import QaSz Qtr QaDT QRE QAr Qar QcB QGF Qdr8 QaT8.
Theorem resume_indexed_frame {F}(s:state 64 F)h hp fp sp fr node live kinds:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s YcZ YcY YG ->YMc s fr node hp live kinds ->YK8 s fr node.
Proof.
intros M Ap Ord Pool Typed In Layout Saved;pose proof Pool as(out&dst&sec&_&_&_&_&Work&_&_&_&_&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold Yg2 in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YMc in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply Ybif;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qdr9.
Module QdrA.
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
Import QN QT Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import alignment.
Import QRE QaSz QAr QaT0 QgL QaSw QaQ QaL9 Q84 Q61 Qsr QAT Qae QlV Qdr8 Qdr6 QaT1.
Theorem frame_indexed_pool {F}(s t:state 64 F)h hp next live kinds:YdA s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n next ->Yn t next -> (forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdA t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros(out&dst&sec&Hp&Hash&Idx&Room&WS&DS&Above&Sec&Blocks&Graph&Paths&High) (Values&Cache&Edges)Al Grow Next Gl Dom Be Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
assert(H:forall n,live n ->Yu4(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;apply Field;[exact I|destruct K as[->| ->];cbn[Yc6];lia]. }
split.
- exists out,dst,sec;split;[exact Next|rewrite !Gl by auto].
split;[exact Hash|split;[exact Idx|split;[lia|split;[exact WS|split;[exact DS|split;[exact Above|]]]]]].
split;[rewrite Old;[exact Sec|rewrite Yq by lia;lia]|split].
+split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)].
+split;[exact(holds_local(Ylx kinds live) (memory s) (memory t)G Graph)|split].
*intros n I K;destruct(Paths n I K)as(key&len&P&L&V&Away);exists key,len.
rewrite !H by(assumption||auto);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct V as[Z|(Fit&Bytes)];[left;exact Z|right;split;[lia|]].
assert(Nib:forall a,YNd key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(YcFw key len(w2n hp)a Fit Limit Cell);apply Old.
assert(A:aligned 3 a)by(destruct Cell as(i&_& ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,A;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in A;lia. }
pose proof(holds_local(YcFu(memaddrs s)(be s)key(w2n len))_ _ Nib Bytes)as Fm.
intros i I0;destruct(Fm i I0)as(w&W&Small);exists w;split;[unfold Yio;rewrite Dom,Be;exact W|exact Small].
*intros n I K key len P L;rewrite H in P,L by(assumption||auto);exact(High n I K key len P L).
- split.
+apply(holds_local(YTG h kinds live)(memory s)(memory t));[|exact Values];intros a Cell;destruct(YcfG _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
+split.
*apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkQ(kinds n));lia].
*intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
-- rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
-- intros i B;unfold Ylm;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End QdrA.
Module QdrB.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIw.
Import Parameters.
Import QaT1 QaTP QuD QaSz QRE Qar QcB Qtr Qo6 Qqu QaDX Qa4 ProtectedGlobal QaM QGF.
Import QdrA Qdr8 QaTR.
Theorem push_indexed_pool {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp frames ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s YcZ YcY YG ->Ya s(strlit "child")node ->evaluate(YL8,s)=(None,t) ->exists q next,YkH t q(q::frames) /\memory t(q+n2w 8)%w=Word node/\YK8 t q node/\ w2n hp<=w2n next<=w2n Yy/\YdA t h next live kinds/\indexed_node_data t h live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena Ordered Stack Pool Typed In Lay Child Run.
pose proof Pool as(out&dst&sec&H&_&_&_&Work&_).
pose proof Ordered as(_&Cap&Lo&Order&Upper&Al&_);pose proof Arena as(Hp&Fp&Sp).
assert(Low:w2n YG<=w2n h)by(unfold Yg2 in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
destruct(Ycfn s t hp fp sp frames node M Arena Ordered Stack Child(indexed_node_begin s h hp live kinds node M Pool Typed In Low Cap Lay)Run)as(Packed&Nd&Data).
pose proof Stack as(_&_&Top&Links).
destruct(YbGO s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Child Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(Ybir YL8 s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 12)YL8=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbU k _(YbM k 12)YL8 Check s t None(proj1 M)Run). }
destruct(frame_indexed_pool s t h hp next live kinds Pool Typed Al(proj1 Grow)Next Gl Dom Be(fun a B=>Old a(or_introl B)))as(P&D).
eexists;exists next;split;[exact Packed|split;[exact Nd|split;[exact Data|split;[exact Grow|auto]]]].
Qed.
End QdrB.
Module QdrC.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIw.
Import Parameters.
Import QaTQ QaTR QaTM QaTK QaTJ QaSz QRE Qar Qo6 Qae QcB QAr QGF QaSk Qqu QaTP QkU QdrB Qdr8 QaTS.
Theorem push_waiting_frames {F}(s t:state 64 F)h hp fp sp live kinds frames node:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp frames ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yb5 s YcZ YcY YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y4L s fr hp live kinds) ->evaluate(YL8,s)=(None,t) ->exists q next,YkH t q(q::frames) /\w2n hp<=w2n next<=w2n Yy/\ YdA t h next live kinds/\indexed_node_data t h live kinds/\Y7R t(q::frames)next live kinds/\ forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Lay Ch Wait Run.
pose proof Pool as(o&d&sec&_&_&_&Room&Work&_&_&_&Blocks&Graph&_).
assert(Low:w2n YG<=w2n h)by(unfold Yg2 in Work;pose proof(N.le_max_l(w2n YG)(w2n o+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low(proj1(proj2 Ord))Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=Ynl(kinds node))in Tag;subst k.
destruct(Ycfo s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(lia)Run)as(heap&H&Data&Cur).
destruct(push_indexed_pool s t h hp fp sp live kinds frames node M Ap Ord Stack Pool Typed In Lay Ch Run)as(q&next&P&Nd&_&Grow&Pnext&TypedNext&W).
pose proof Pnext as(_&_&_&Np&_);unfold Yn in H;rewrite H in Np;injection Np as<-.
pose proof(Ycfn s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Pact&_);pose proof(proj1 P)as Ptr;rewrite(proj1 Pact)in Ptr;injection Ptr as<-.
exists(Yp9(n2w 48)sp),heap;split;[exact P|split;[exact Grow|split;[exact Pnext|split;[exact TypedNext|split;[|exact W]]]]].
pose proof P as(_&Lower&_&_&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycfk s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply W;[left;exact Older|right;pose proof(Ycey _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
End QdrC.
Module QdrD.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIw.
Import Parameters.
Import QaTE QaSw QgL QaT0 QAr QaQ Qtr QaDN QcB Qa8M Qae Qdr6 QaTH.
Theorem finish_indexed_value_cache {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->Yn s hp ->YjO(w2n hp)live kinds ->holds(Ylx kinds live)(memory s) -> (forall c,live c ->w2n YG<=w2n c) ->live node ->Yb5 s YcZ YcY YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YK8 s fr node ->holds(YTG h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->evaluate(Yzx,s)=(None,t) ->holds(YTG h kinds live)(memory t) /\holds(indexed_cache_nodes live)(memory t).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Values Cache Run.
split.
- apply(holds_local _(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YcfG _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply(Ycfb s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit);try assumption;destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(YbiQ s t fr node M Top Nd Data Run)as(buf&bytes&Ptr&Room&_&Len&_).
assert(Base:w2n YG<=w2n buf).
{ assert(E:hp=buf)by(pose proof H as Q;unfold Yn,Ya in Q;rewrite Q in Ptr;injection Ptr as E;exact E);rewrite<-E.
pose proof(High node In)as Hi;pose proof(proj1 Blocks node In)as Fit;lia. }
rewrite Len;change(w2n(n2w bytes:word64)<=YldL);change(w2n Yy)with 2952790016 in Room;change(w2n YG)with 2701132496 in Base.
rewrite w2n_n2w,N.mod_small;[change YldL with 251657520;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YkQ(kinds n))as Size.
rewrite(Ycfb s t hp live kinds fr node n 16 M H Blocks Graph High In Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia)Layout Top Nd Data Run);exact Old.
Qed.
End QdrD.
Module QdrE.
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
Import QN QT QU QQ Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qad QaIw.
Import alignment.
Import QaTF QaTG QaTH QaT5 QRE QaSz Qtr Qa8M QcB QAr QGF QaDX Qa4 ProtectedGlobal QaM.
Import QdrD Qdr8 QaTI.
Theorem finish_indexed_pool {F}(s t:state 64 F)h hp live kinds fr node:mapped s ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Yb5 s YcZ YcY YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YK8 s fr node ->evaluate(Yzx,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\YdA t h next live kinds/\indexed_node_data t h live kinds.
Proof.
intros M(out&dst&sec&Hp&Out&Dst&Room&WS&DS&High&Sec&Blocks&Graph&Paths&Above) (Val&Cache&Edges)Al Cap In Layout Top Nd Data Run.
assert(Low:w2n YG<=w2n h)by(unfold Yg2 in WS;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(Ybir Yzx s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Growth).
destruct(Ycfc s t h hp next live kinds fr node M Hp Al(proj1 Growth)Blocks Graph Low High In Layout Top Nd Data Run Paths Above)as(P&A).
destruct(Ycfd s t hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Run)as(G&E).
destruct(finish_indexed_value_cache s t h hp live kinds fr node M Hp Blocks Graph Nodes In Layout Top Nd Data Val Cache Run)as(V&C).
assert(Addr:w2n(h+n2w 8)%w=w2n h+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(S:memory t(h+n2w 8)%w=Word sec).
{ rewrite<-Sec;apply(YcfP s t hp live kinds fr node _ M Hp Blocks Graph In);try assumption;try lia.
intros(n&I&B);pose proof(High n I);lia. }
exists next;split;[exact Growth|split;[|exact(conj V(conj C(E Edges)))]].
exists out,dst,sec;split;[exact Next|split].
- rewrite(YbU(strlit "mpt_hash_scratch")_(YbM _ 12)Yzx ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Out.
- split.
+rewrite(YbU(strlit "mpt_key_scratch")_(YbM _ 12)Yzx ltac:(vm_compute;reflexivity)s t None(proj1 M)Run);exact Dst.
+assert(B:YjO(w2n next)live kinds)by(split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]).
repeat first[assumption|split|lia].
Qed.
End QdrE.
Module QdrF.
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
Import QN QT QU QQ Qbe QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIw.
Import alignment.
Import QaTI QaSk QaSz Qa8M Qo6 QRE Qtr QcB Qqu Qlc QaSf QdrE Qdr8 QaTT.
Theorem pop_indexed_pool {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb5 s YcZ YcY YG ->YK8 s fr node ->evaluate(YW7,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\YdA t h next live kinds/\indexed_node_data t h live kinds/\ YkH t sp rest/\(forall a,Ycen(w2n hdr)a ->memory t a=memory s a).
Proof.
intros M Packed Nd Pool Typed Al Cap In Below Layout Data Run.
assert(W:forall mid,evaluate(Yzx,s)=(None,mid) ->forall a,List.In a(fr::rest) \/Ycen(w2n hdr)a ->memory mid a=memory s a).
{ intros mid E;exact(Ycez s mid h hp hdr live kinds node sp fr rest M Packed Nd Pool In Below Cap Layout Data E). }
destruct(YbIX s t sp fr rest(proj1 M)Packed(fun mid E a I=>W mid E a(or_introl I))Run)as(Stack&_).
destruct(Ya5 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(Yzx,s)=(None,mid))in Fin.
destruct(finish_indexed_pool s mid h hp live kinds fr node M Pool Typed Al Cap In Layout(proj1(proj2(proj2 Packed)))Nd Data Fin)as(next&Grow&P&D).
destruct(Yc5 _ _ _ _ Pop)as(v&_& ->).
exists next;split;[exact Grow|split;[exact P|split;[exact D|split;[exact Stack|]]]].
intros a I;exact(W mid Fin a(or_intror I)).
Qed.
End QdrF.
Module QdrG.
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
Import QN QT QU QQ Qbe QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ Qad QaIw.
Import alignment.
Import QaTT QaTJ QaSz QaSf Qo6 QRE Qtr QcB Qqu QdrF Qdr8 QaTU.
Theorem pop_waiting_frames {F}(s t:state 64 F)h hp(hdr:word64)live kinds node sp fr rest:mapped s ->YkH s sp(fr::rest) ->Ya s(strlit "nd")node ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->w2n hdr<=w2n h ->Yb5 s YcZ YcY YG ->YK8 s fr node ->(forall p,List.In p rest ->Y4L s p hp live kinds) ->evaluate(YW7,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\YdA t h next live kinds/\indexed_node_data t h live kinds/\ YkH t sp rest/\(forall a,Ycen(w2n hdr)a ->memory t a=memory s a) /\ forall p,List.In p rest ->Y4L t p next live kinds.
Proof.
intros M Stack Nd Pool Typed Al Cap In Low Lay Data Rest Run.
destruct(pop_indexed_pool s t h hp hdr live kinds node sp fr rest M Stack Nd Pool Typed Al Cap In Low Lay Data Run)as(next&Grow&P&T&S&Keep).
exists next;split;[exact Grow|split;[exact P|split;[exact T|split;[exact S|split;[exact Keep|]]]]].
destruct(Ya5 _ _ _ _ Run)as(mid&Fin&Pop);destruct(Yc5 _ _ _ _ Pop)as(v&_& ->).
exact(Ycff s mid rest h hp next live kinds node fr M(proj1(proj2(proj2 Stack)))Nd Pool In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
End QdrG.
Module QdrH.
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
Import QN QT QQ Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIw.
Import alignment.
Import Parameters.
Import QaT1 Qa7t Qa8P QaSz QRE Qae Qo6 Qa4 ProtectedGlobal QaM.
Import QdrA Qdr8 QaTY.
Theorem scan_indexed_pool {F}(s t:state 64 F)h hp sp live kinds fr rest:mapped s ->YkH s sp(fr::rest) ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(YrN,s)=(None,t) ->YkH t sp(fr::rest) /\YdA t h hp live kinds/\indexed_node_data t h live kinds/\ forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Typed Al Cap Run;pose proof Pool as(out&dst&sec&Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbGF _ _ _ Tail)as Room.
assert(A:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yq;unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbHC s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbU(strlit "heap_ptr")_(YbM _ 4)YrN(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Gl:forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;assert(Check:call_global_check k(preserves_key k 4)YrN=true)by(destruct K as[->| ->];vm_compute;reflexivity).
exact(YbU k _(YbM k 4)YrN Check s t None(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(frame_indexed_pool s t h hp hp live kinds Pool Typed Al(N.le_refl _)Ht Gl Dom Be Old)as(P&D).
exact(conj(YbId s t sp fr rest(proj1 M)Stack Run)(conj P(conj D W))).
Qed.
End QdrH.
Module QdrI.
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
Import QN QT QU QQ Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qad QaIw.
Import alignment.
Import Parameters.
Import QaTY QaTc QaTa QaT6 QaDU QaTW QaT8 Qa7t Qtf Qms QdH QRE QAr QaSz Qo6 QdrH Qdr8 QaTd.
Theorem scan_indexed_frame {F}(s t:state 64 F)h hp sp live kinds fr rest node i:mapped s ->YkH s sp(fr::rest) ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Ynl(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YMc s fr node hp live kinds ->evaluate(YrN,s)=(None,t) ->YMc t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ Ycfy t live/\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur B Saved Run.
destruct(Ycg2 s t h hp live kinds node fr sp rest i M Pool Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(scan_indexed_pool s t h hp sp live kinds fr rest M Stack Pool Typed Al Cap Run)as(_&_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YMc in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[Ynl]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))Ycfs YbHE,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbHE,s)=(None,t))in Run.
cbv[YbHE YrN YhW first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YcfR s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybii;unfold Ybij in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
End QdrI.
Module QdrJ.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIw QaN.
Import Parameters.
Import QaTN QaTS QaTU QaTX QaTK QaTd QaTY QaTJ QaT8 QRE QaSz Qo6 Qar Qqu Qa7t QAr QcB QaSf Qu8 QaM QdrC QdrG QdrI QdrH Qdr9 Qdr8 QaTe.
Theorem indexed_scan_and_decision {F}(s u t:state 64 F)h hp(hdr:word64)fp sp fr rest live kinds node i:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp(fr::rest) ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->w2n hdr<=w2n h ->Yb5 s YcZ YcY YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Ynl(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YMc s fr node hp live kinds ->(forall p,List.In p rest ->Y4L s p hp live kinds) ->evaluate(YrN,s)=(None,u) ->evaluate(If Yb77 YL8 YW7,u)=(None,t) ->exists frames ptr next,YkH t ptr frames/\YdA t h next live kinds/\indexed_node_data t h live kinds/\ Y7R t frames next live kinds/\forall a,Ycen(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M Ap Ord Stack Pool Typed In Below Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(Ycfl s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&Old).
destruct(scan_indexed_pool s u h hp sp live kinds fr rest M Stack Pool Typed Al Cap Scan)as(Su&Pu&Tu&_).
destruct(scan_indexed_frame s u h hp sp live kinds fr rest node i M Stack Pool Typed Al Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof Pool as(_&_&_&_&_&_&Hroom&_).
pose proof(YI _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybg(strlit "nd")YrN eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbGB s u YrN _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YL8 YW7,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(YW7,u)=(None,t))in Choice.
destruct(pop_waiting_frames u t h hp hdr live kinds node sp fr rest Mu Su Ndu Pu Tu Al Cap In Below Lu(resume_indexed_frame u h hp fp sp fr node live kinds Mu Au Ord Pu Tu In Lu Du)Wu Choice)as(next&Grow&P&T&S&W&Rest).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact T|split;[exact(Ycfi t rest next live kinds Rest)|]]]].
intros a I;rewrite W by exact I;apply Old;destruct I;lia.
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YL8,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live).
pose proof(Ycfu s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y4L u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGF _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(push_waiting_frames u t h hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Tu Live Lu Ch ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(q&next&S&Grow&P&T&Frames&W).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact T|split;[exact Frames|]]]].
intros a I;destruct I as(_&Small);rewrite W by(left;lia);apply Old;lia.
Qed.
End QdrJ.
Module QdrK.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ QaIw.
Import QaTe QaTK QaSz Qms Qo6 QRE QAr QcB Qar QaSf QaC Qa8L QgX Qa8Q QdrJ Qdr8 QaTf.
Theorem indexed_encoding_row {F}(s t:state 64 F)h hp(hdr:word64)sp fr rest live kinds:mapped s ->YZ s ->YkH s sp(fr::rest) ->YdA s h hp live kinds ->indexed_node_data s h live kinds ->Y7R s(fr::rest)hp live kinds ->w2n hdr<=w2n h ->Yb5 s YcZ YcY YG ->evaluate(YhW,s)=(None,t) ->exists frames ptr next,YkH t ptr frames/\YdA t h next live kinds/\indexed_node_data t h live kinds/\ Y7R t frames next live kinds/\forall a,Ycen(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool Typed((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Below Lay Run.
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_);rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(Yd3 _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YwA s _ fr 8 node nd Top Ncell Read)as ->.
destruct(Yd3 _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=Ynl(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(Ynl(kinds node)))by(apply(YwA u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(Yd3 _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(Yd3 _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya5 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en YbB fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(Ynl(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:YkH en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(indexed_scan_and_decision en mid last h hp hdr fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool Typed In Below Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Ty&Walk&Older).
exists frames,nextptr,next;split;[repeat(apply YbIg;[discriminate|]);exact Final|].
exact(conj P(conj Ty(conj Walk Older))).
Qed.
End QdrK.
Module QdrL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT Qms QJ Qjb.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import QaM.
Import Parameters.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIw.
Import Qaez QaTf QaTK QaT8 QaTd QaTY QaTN QRE QaSz QcB Qjb Qa7t Qtr Qo6 Qar QgX QgS Qa8L QAr Qc0 QQ QdrK Qdr9 QdrI QdrH Qdr8.
Import Qa4 ProtectedGlobal Qp0 Qaf3.
Import QaW QG Qms QJ Qaf9.
  Definition loop_inv {F}(s:state 64 F)h live kinds:=mapped s/\YZ s/\ Yb5 s YcZ YcY YG/\ exists sp frames hp,YkH s sp frames/\YdA s h hp live kinds/\indexed_node_data s h live kinds/\ Y7R s frames hp live kinds.
Local Example back_checks2:Yxj mW mS/\Yxj mS mF/\Yxj mF mCh/\Yxj mCh mK/\Yxj mK mR/\Yxj mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:Ye1 mS QG.entry_call=[scan_seq] /\Ye1 mF QG.entry_call=[YdOS] /\ Ye1 mCh QG.entry_call=[YdOR] /\Ye1 mK QG.entry_call=[k_dec] /\ Ye1 mR QG.entry_call=[YhW] /\Ye1 mL QG.entry_call=[YSr].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chain_finish_data {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdP4=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YrN,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,YkH u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YK8 u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YAV]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YAV]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)YbB=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbB)by exact(YeO YbB(YrN,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbB in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[YAV]in Top.
assert(Top0:Ya(dec_clock w)YbB fr0)by exact Top.
pose proof(YwA _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=Ynl(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(Ynl(kinds n)))by(apply(YwA _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(Ynl(kinds n))))in Scan.
assert(K:Ya en YbB fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(Ynl(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:YkH en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(Ycfl en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YAV]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeO(strlit "nd")(YrN,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YhW=true/\ call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YhW=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem loop_inv_step {F}(w u:state 64 F)h live kinds:loop_inv w h live kinds ->child_run YSr w YSr u ->loop_inv u h live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Typed&Frames)Edge.
destruct(YdOf w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdOf w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YAV]in Top.
unfold Yig,Yvt in Eg;cbn[eval]in Eg;unfold Ya,YbB in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(indexed_encoding_row(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)as(frames' &ptr&next&Pk' &Pool' &Typed' &Frames' &_).
destruct walk_sponge as(Cs&Cp).
split;[exact(YI _ _ _ _ Run Md)|split;[exact(YbHK(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb5 in*;rewrite(YbU _ _(YbM(strlit "keccak_st")8)YhW Cs(dec_clock w)u _(proj1 Md)Run), (YbU _ _(YbM(strlit "keccak_pad")8)YhW Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
End QdrL.
Module QdrM.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw.
Import Parameters.
Import QaSz QRE ProtectedGlobal QJ.
Import Qdr8 QaTi.
Definition typed_encoding_root {F}(s:state 64 F)h node:=exists hp live kinds,YdA s h hp live kinds/\indexed_node_data s h live kinds/\live node.
End QdrM.
Module QdrN.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qbx Qds QeC Qhc Qfo QmY Qg3 QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds Qg3 Qqx QaY QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import Qad QbIt QaY Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import QN QT QU QQ Qbx QbT Qay.
Import List Lia Bool.
Import Qa83 QZH Qad Qdd QdYd QdYc QJe Q9R QdYf Qdr6.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YldN:N:=Eval vm_compute in sharp_steps YldL.
Lemma YldO n:n<=YldL ->sharp_steps n<=YldN.
Proof.
intro H;change YldN with(sharp_steps YldL);unfold sharp_steps.
apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.div_le_mono;[discriminate|exact H].
Qed.
Definition hash_body:=Yh guestFn_node_hash_cached.
Definition ref_body:=Yh guestFn_node_write_ref.
Print YldN.
Section Reference.
Context {F:Type}.
Implicit Types s t u v:state 64 F.
Local Abbreviation work:=(@QbT.Ybq F).
Fixpoint leaves(p:prog 64):bool:=match p with Seq a q=>(leaves a||leaves q)%bool|panLang.Return _=>true|Raise _ _=>true|_=>false end.
Lemma leaves_sound:forall p s u,leaves p=true ->evaluate(p,s)<>(None,u).
Proof.
fix IH 1;intros p s u L E;destruct p;try discriminate L.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]v]eqn:A;[discriminate E|].
cbn[leaves]in L;apply orb_true_iff in L as[L|L];[exact(IH p1 s v L A)|exact(IH p2 v u L E)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Lemma passed s u g p:leaves p=true ->evaluate(If g p panLang.Skip,s)=(None,u) ->u=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|x|x y]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as ->;auto.
- exfalso;exact(leaves_sound _ _ _ L E).
Qed.
Lemma equal_guard s e x:eval s e=Some(ValWord x) ->eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->x<>n2w 0.
Proof.
intros A E Z;subst x;cbn[eval]in E;rewrite A in E;cbn in E;discriminate E.
Qed.
Local Ltac quiet M:=apply QdYe.YlBl; [exact M|vm_compute;reflexivity].
Local Ltac chain s M a b:=refine(Q9R.work_most s _ _ _(QJe.flat_seq s _ _ a b _ _)_); [|let u:=fresh "u" in let E:=fresh "E" in intros u E;pose proof(YI _ _ _ _ E M)as MapNext|vm_compute;discriminate].
Local Ltac choose s n:=refine(Q9R.work_most s _ _ _(QdYc.flat_if s _ _ _ n _ _)_); [intros w G Z|intros|vm_compute;discriminate].
Local Ltac copy32 s M:=refine(Q9R.work_most s _ _ _(QJe.flat_seq s _ _ 1200 30 _ _)_); [refine(QdYf.short s _ _(panLang.Const(n2w 32)) (n2w 32)M eq_refl(N.le_refl 32)_);vm_compute;discriminate|intros y Y;quiet(YI _ _ _ _ Y M)|vm_compute;discriminate].
Lemma YldP:YaI QdYP.YMX(strlit "mpt_fail")=Some 5.
Proof. vm_compute;reflexivity. Qed.
Lemma YldQ s e:mapped s ->work s(If(Cmp Equal(panLang.Load One(Op asm.Add[Var Local e;panLang.Const(n2w 8)]))(panLang.Const(n2w 0))) (Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 13)])panLang.Skip)200.
Proof.
intro M;choose s 50;[|quiet M].
refine(Q9R.work_most _ _ _ _(QJe.flat_call s _ _ _ 5(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)s _ _ b l r 5 M YldP En).
Qed.
Definition fee n:=YldN+n.
Lemma YldR s node n:mapped s ->Ya s(strlit "node")node ->eval s(Yi3 16)=Some(ValWord n) ->w2n n<=YldL ->work s hash_body(fee 3000).
Proof.
intros M Nd Ln Fit;unfold hash_body,guestFn_node_hash_cached;cbn[Yh body].
refine(Q9R.work_most s _ _ _(QdYd.YOP s _ _ _ _(fee 2800)_)_);[|vm_compute;discriminate].
intros c Ec;set(s0:=set_var _ c s);assert(M0:mapped s0)by exact M.
assert(N0:Ya s0(strlit "node")node)by exact Nd.
assert(L0:eval s0(Yi3 16)=Some(ValWord n))by(rewrite(YPN s s0 node 16 Nd N0 eq_refl eq_refl);exact Ln).
clearbody s0;clear Ec c.
chain s0 M0 100(fee 2600);[quiet M0|].
apply passed in E as(-> &_);[|reflexivity];clear MapNext.
chain s0 M0 200(fee 2300);[exact(YldQ s0 _ M0)|].
apply YIy in E;[subst u|exact(proj1 M0)];clear MapNext.
refine(Q9R.work_most s0 _ _ _(QJe.flat_bind s0 _ _ _ _ _ 100(fee 2000)_ _)_);[| |vm_compute;discriminate].
{ intros b l r En;exact(YlBU(strlit "alloc")s0 _ b l r 100(YKj F)M0 En). }
intros b l r v z En Run.
destruct(entered s0(strlit "alloc") [panLang.Const(n2w 32)]b l r _ _ _[ValWord(n2w 32)] (proj1 M0)alloc_known eq_refl En)as(-> & ->).
match type of Run with evaluate(_,?x)=_=>set(e1:=x)in Run end.
assert(W1:Ya e1(strlit "n")(n2w 32))by reflexivity.
destruct(Yd8 e1 z(n2w 32)v(proj1 M0)W1 Run)as(p&_&_&_& -> &Mz&_).
pose proof(YI _ _ _ _ Run M0)as Mz1.
match goal with|-QbT.Ybq ?st _ _=>set(s2:=st)end.
assert(M2:mapped s2)by exact Mz1.
assert(N2:Ya s2(strlit "node")node).
{ change(FLOOKUP(FUPDATE(locals s0)(strlit "h",ValWord p))(strlit "node")=Some(ValWord node)).
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact N0]. }
assert(L2:eval s2(Yi3 16)=Some(ValWord n)).
{ rewrite(YPN s0 s2 node 16 N0 N2);[exact L0|rewrite(proj2 M2),(proj2 M0);reflexivity|exact(f_equal(fun m=>m(node+n2w 16)%w)Mz)]. }
refine(Q9R.work_most s2 _ _ _(QJe.flat_seq s2 _ _(fee 200)100(Q9R.work_most s2 _ _ _(QJe.flat_call s2 _ _ _(fee 0) (or_intror eq_refl)_)_)_)_);[|vm_compute;discriminate| |vm_compute;discriminate].
{ intros b3 l3 r3 En3.
refine(YlBT(strlit "keccak256")_ s2 _ b3 l3 r3(fee 0) (keccak_spec F)M2 En3 _).
intros vs w Q;cbn[extra.OPT_MMAP]in Q.
match type of Q with context[eval s2(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 16)]))]=>change(eval s2(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 16)])))with(eval s2(Yi3 16))in Q end.
rewrite L2 in Q.
destruct(eval s2 _)as[a1|]in Q;[|discriminate Q].
destruct(eval s2(Var Local(strlit "h")))as[a3|]in Q;[|discriminate Q].
injection Q as<-;unfold priced,sharp_price;pose proof(YldO _ Fit)as Le.
assert(Fe:fee 0=YldN)by apply N.add_0_r;rewrite Fe;split;[intros k H|intros _ _ k H _];exact(N.le_trans _ _ _ H Le). }
intros u Eu;quiet(YI _ _ _ _ Eu M2).
Qed.
Lemma guard_reads s e:eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->exists x,eval s e=Some(ValWord x) /\x<>n2w 0.
Proof.
intros E;cbn[eval]in E;destruct(eval s e)as[[[x]|a|a b]|];try discriminate E.
exists x;split;[reflexivity|intros ->;cbn in E;discriminate E].
Qed.
Lemma YldS s child tag y:Ya s(strlit "child")child ->memory s child=panSem.Word tag ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 0)]))=Some(ValWord y) ->y=tag.
Proof.
intros Ch Tag Y.
destruct(QdLN.loaded_word s(strlit "child")child 0 _ Y Ch)as(x&V&E).
change(memory s(child+n2w 0)%w=panSem.Word x)in E;rewrite(proj1 WORD_ADD_0),Tag in E;injection V as ->;injection E as E;symmetry;exact E.
Qed.
Lemma YldT s x a o y:Ya s x a ->eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const o]))=Some y ->memaddrs s(a+o)%w.
Proof.
intros A E;pose proof(Ybj s x a o A)as I.
unfold increment in I;set(e:=Op asm.Add[Var Local x;panLang.Const o])in*;clearbody e;cbn[eval]in E;rewrite I in E.
cbn[mem_load mem_load_f is_wf_shape ValWord]in E.
destruct(classical_dec(pred_set.IN(a+o)%w(memaddrs s)))as[D|D];[exact D|discriminate E].
Qed.
Lemma YldU:FLOOKUP Yi(strlit "node_hash_cached")=Some([(strlit "node",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.
  Definition YldV s:=forall child tag n,Ya s(strlit "child")child ->memory s child=panSem.Word tag ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n) ->child<>n2w 0 ->tag<>n2w 0 ->w2n n<=YldL.
Lemma YldW s child tag:mapped s ->Ya s(strlit "child")child ->memory s child=panSem.Word tag ->YldV s ->work s ref_body(fee 13000).
Proof.
intros M Ch Tag Short;unfold ref_body,guestFn_node_write_ref;cbn[Yh body].
chain s M 100(fee 12800);[quiet M|].
apply passed in E as(-> &G1);[|reflexivity];clear MapNext.
pose proof(equal_guard s(Var Local(strlit "child"))child Ch G1)as Nz.
chain s M 1600(fee 11000).
{ choose s 1500;[|quiet M].
chain s M 100 1300;[quiet M|].
copy32 u MapNext. }
apply passed in E as(-> &G2);[|reflexivity];clear MapNext.
chain s M 200(fee 10500);[exact(YldQ s _ M)|].
apply YIy in E;[subst u|exact(proj1 M)];clear MapNext.
refine(Q9R.work_most s _ _ _(QdYd.YOP s _ _ _ _(fee 10300)_)_);[|vm_compute;discriminate].
intros rp R;refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(fee 10100)_)_);[|vm_compute;discriminate].
intros rl L.
destruct(YgT _ _ _ L)as(n& ->).
change(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n))in L.
assert(Tz:tag<>n2w 0).
{ destruct(guard_reads s _ G2)as(y&Y&Ny);rewrite<-(YldS s child tag y Ch Tag Y);exact Ny. }
pose proof(Short child tag n Ch Tag L Nz Tz)as Fit.
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Ce:Ya entry(strlit "child")child)by exact Ch.
assert(Le:eval entry(panLang.Load One(Op asm.Add[Var Local(strlit "child");panLang.Const(n2w 16)]))=Some(ValWord n))by exact L.
chain entry Me 1500(fee 8000).
{ choose entry 1400;[|quiet Me].
destruct(QdYf.small entry w G Z)as(m&N&Bound).
chain entry Me 1200 100;[refine(QdYf.short entry _ _ _ m Me N Bound _);vm_compute;discriminate|quiet MapNext]. }
apply passed in E as(-> &_);[|reflexivity];clear MapNext.
refine(Q9R.work_most _ _ _ _(QJe.flat_bind entry _ _ _ _ _(fee 3000)2000 _ _)_);[| |vm_compute;discriminate].
- intros b l r En.
destruct(entered entry(strlit "node_hash_cached") [Var Local(strlit "child")]b l r _ _ _[ValWord child] (proj1 Me)YldU ltac:(cbn[extra.OPT_MMAP];change(eval entry(Var Local(strlit "child")))with(FLOOKUP(locals entry)(strlit "child"));rewrite Ce;reflexivity)En)as(-> & ->).
match goal with|-QbT.Ybq ?st _ _=>set(callee:=st)end.
assert(Nc:Ya callee(strlit "node")child)by reflexivity.
refine(YldR callee child n Me Nc _ Fit).
destruct(QdLN.loaded_word entry(strlit "child")child 16 _ Le Ce)as(x&V&Cell).
change(memory s(child+n2w 16)%w=panSem.Word x)in Cell;injection V as ->.
refine(Qmv.Yejc callee _(child+n2w 16)%w x(Ybj callee _ _ _ Nc)_ Cell).
exact(YldT entry(strlit "child")child(n2w 16)_ Ce Le).
- intros b l r v z En Run.
match goal with|-QbT.Ybq ?st _ _=>set(last:=st)end.
assert(Ml:mapped last)by exact(YI _ _ _ _ Run Me).
chain last Ml 100 1500;[quiet Ml|].
copy32 u MapNext.
Qed.
End Reference.
End QdrN.
Module QdrO.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import QjB ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Q6H.
Import alignment.
Import QaQ Qpy QZH Qar Qa8a Q6H QU Qa8b QaS Qa8c.
Import SourceSemantics.
Import QyY.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QU QQ Qds QeC Qhc Qfo QmY QbA QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QbA QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import Qao QN QT QU QQ QbT Qay.
Import List Lia Bool.
Import QZH QdYc QJe Q9R QdYf Qdr6.
Import Q6H QaS Qa8a Qa8b Qa8c QyY QdrN.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition YldX(child tag len:N->word 64):Prop:=forall i,i<16 ->child i<>n2w 0 ->tag i<>n2w 0 ->w2n(len i)<=YldL.
Definition slot_fee:N:=fee 14000.
Definition YldY:N:=Eval vm_compute in 10+17*(slot_fee+10).
Section Loop.
Context {F:Type}.
Implicit Types s t u v:state 64 F.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma loop_rule s g p a b:(forall t r,evaluate(p,dec_clock s)=(r,t) ->YaBY r) -> (forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->work(dec_clock s)p a/\forall u,evaluate(p,dec_clock s)=(None,u) ->work u(While g p)b) ->work s(While g p) (YA(While g p)+(a+b)).
Proof.
intros Plain Body r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;apply N.add_le_mono_l,N.le_0_l].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ injection W as<-;apply N.add_le_mono_l,N.le_0_l. }
destruct(clock s=?0)eqn:K;[injection E as<- <-;contradiction|].
cbn[negb andb]in W;destruct(evaluate(p,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(Body v eq_refl Nz)as(P&Q).
destruct(Yaz YA p(dec_clock s))as[j J].
rewrite<-?YaO,J in W.
destruct res as[res|].
- pose proof(Plain _ _ eq_refl)as Bad.
destruct res;try contradiction;injection E as<- <-;pose proof(P _ _ _ B ltac:(first[discriminate|exact Nt])J)as Le;cbn[Ykh Yix Yn4 YyZ option_map]in W;assert(Kq:k=YA(While g p)+(j+0))by congruence;rewrite Kq;lia.
- pose proof(P _ _ _ B ltac:(discriminate)J)as Le.
cbn[Ykh]in W;destruct(Yaz YA(While g p)u)as[h H];rewrite H in W.
pose proof(Q u eq_refl _ _ _ E Nt H)as Rest.
assert(Kq:k=YA(While g p)+(j+h))by(cbn[option_map Yix Yn4 YyZ]in W;congruence);rewrite Kq;lia.
Qed.
Lemma YldZ s t r:evaluate(YbHt,s)=(r,t) ->YaBY r.
Proof. exact(Ys8 YbHt eq_refl s t r). Qed.
Lemma Ylda:FLOOKUP Yi(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(ref_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yldb s frame node child tag len i:mapped s ->YbJy frame node child tag len ->YldX child tag len ->holds frame(memory s) -> (forall k,k<16 ->ordinaryDomain(slot_address node k)) ->i<16 ->Ya s(strlit "node")node ->Ya s(strlit "j")(n2w i) ->work s YbHt slot_fee.
Proof.
intros M Reads Short Own Table Small Nd J.
destruct(Reads _ Own i Small)as(Cell&Read).
pose proof(YbJt s node i(child i)Nd J ltac:(rewrite(proj2 M);exact(Table i Small))Cell)as Ch.
refine(Q9R.work_most s _ _ _(QJe.flat_bind s _ _ _ _ _(fee 13000)100 _ _)_);[| |vm_compute;discriminate].
- intros b l r En;pose proof En as(vs&Args&_).
lazymatch type of Args with extra.OPT_MMAP _[?a;?d]=_=>change a with YbJk in En,Args;set(out:=d)in En,Args;clearbody out end.
cbn[extra.OPT_MMAP]in Args;rewrite Ch in Args;destruct(eval s out)as[dst|]eqn:Dst;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval s)[YbJk;out]=Some[ValWord(child i);dst])by(cbn[extra.OPT_MMAP];rewrite Ch,Dst;reflexivity).
destruct(entered s(strlit "node_write_ref")_ b l r _ _ _ _(proj1 M)Ylda A2 En)as(-> & ->).
match goal with|-QbT.Ybq ?st _ _=>set(callee:=st)end.
assert(Cc:Ya callee(strlit "child")(child i))by reflexivity.
refine(YldW callee(child i) (theWord(memory s(child i)))M Cc(YbJi _)_).
intros c g n Hc Tag Len Nz Tz;pose proof(eq_trans(eq_sym Cc)Hc)as Hd;injection Hd as<-;clear Hc.
change(memory s(child i)=panSem.Word g)in Tag.
destruct(Read Nz)as(Rt&Rl);rewrite Rt in Tag;injection Tag as<-;specialize(Rl Tz).
destruct(QdLN.loaded_word callee(strlit "child") (child i)16 _ Len Cc)as(x&V&Lc);injection V as<-.
change(memory s(child i+n2w 16)%w=panSem.Word n)in Lc;rewrite Rl in Lc;injection Lc as<-;exact(Short i Small Nz Tz).
- intros b l r v z En Run;apply QdYe.YlBl;[exact(YI _ _ _ _ Run M)|vm_compute;reflexivity].
Qed.
Theorem loop_work s frame floor st pad node buf offset child tag len i: @YbJr F frame floor st pad node buf offset ->YbJy frame node child tag len ->YldX child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped s ->YZ s ->YbJp s floor st pad ->holds frame(memory s) ->i<=16 ->Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w i) ->Ya s YMo(n2w(offset i)) ->work s YbHs((16-i)*(slot_fee+10)+10).
Proof.
intros Layout Reads Short Table;remember(16-i)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i Fuel M Arena Work Own Bound N B J O;change(work s(While write_guard YbHt)(fuel*(slot_fee+10)+10)).
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ change write_guard with(Cmp asm.Less(Var Local(strlit "j"))(panLang.Const(n2w 16)):exp 64);cbn[eval lookup_kvar];rewrite J;cbn[ValWord asm.word_cmp].
destruct(i<?16)eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?i mod 18446744073709551616)=false/\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16)by lia;subst;reflexivity. }
destruct(i<?16)eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
assert(Fx:fuel=(16-(i+1))+1)by lia.
refine(Q9R.work_most s _ _ _(loop_rule s _ _ slot_fee((16-(i+1))*(slot_fee+10)+10) (YldZ _)_)_).
+intros w _ _;split;[exact(Yldb(dec_clock s)frame node child tag len i M Reads Short Own Table Small N J)|].
intros u Step.
destruct(Layout(dec_clock s)i Small M Arena Work Own N B J)as(ch&Ch&Eq&Room&Apart&Perm).
destruct(YbJm(dec_clock s)u ch buf(offset i)i M B O J Ch Room Step)as(Ou&Ju&Au&Keep).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")YbHt eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite(Ybg(strlit "buf")YbHt eq_refl _ _ _ Step Logic.I);exact B).
rewrite<-Eq in Ou.
exact(IH(16-(i+1))ltac:(lia)u(i+1)eq_refl(YI _ _ _ _ Step M) (Au Arena) (YbJq(dec_clock s)u floor st pad M Work Step) (Keep frame Apart Perm Own)ltac:(lia)Nu Bu Ju Ou).
+assert(Q:YA(While write_guard YbHt)<=10)by(vm_compute;discriminate).
rewrite Fx;lia.
- refine(Q9R.work_most s _ _ _(loop_rule s _ _ 0 0(YldZ _)_)_).
+intros w Gw Nz;rewrite G in Gw;injection Gw as<-;contradiction.
+assert(Q:YA(While write_guard YbHt)<=10)by(vm_compute;discriminate);lia.
Qed.
End Loop.
End QdrO.
Module QdrP.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qiw Qf0 Qar QtU QbX QbY QFS Qbe Qr7 Q8l Qa7x Q6y.
Import alignment.
Import Qa86 Qa7s QqX Qbt Q8l QfV.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qiw Qf0 Qar QtU QbX QbY QFS Qbe Qr7 Q8l Qa7x Q6y.
Import alignment.
Import Qa86 QaQ Qbt Qpy QZH Qar QU QaZ QaS.
Import SourceSemantics.
Import Q9t.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qiw Qf0 Qar QtU QbX QbY QFS Qbe Qr7 Q8l Qa7x Q6y.
Import alignment.
Import Qa86 QaQ Qbt Qpy QZH Qar QU QaZ QaS.
Import SourceSemantics.
Import Q9t.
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
Import QN QT QU QaM QJ QaZ QQ Qaj.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qiw Qf0 Qar QtU QbX QbY QFS Qbe Qr7 Q8l Qa7x Q6y.
Import alignment.
Import Qa86 QaQ Qbt Qpy QZH Qar QU QaZ QaS.
Import SourceSemantics.
Import Q9t.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qao QN QT QU QQ Qbx Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM Qao QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import Qbx QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qaj Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import Qad QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import Qao QN QT QU QQ Qbx QbT Qay.
Import List Lia Bool.
Import Qax QZH Qad QdYd QdYc QJe Q9R QdYf.
Import QaS.
Import Qa7s Qa86 Q6y Q9t QdrN QdrO.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition call_price f:=match YaI QdYP.YMX f with Some n=>n|None=>0 end.
Definition length_price:N:=Eval vm_compute in call_price(strlit "rlp_list_header_len").
Definition header_price:N:=Eval vm_compute in call_price(strlit "rlp_encode_list_header").
Definition Yldc:N:=Eval vm_compute in call_price(strlit "rlp_encode_bytes").
Print length_price.
Print header_price.
Print Yldc.
Lemma Yldd:YaI QdYP.YMX(strlit "rlp_list_header_len")=Some length_price/\YaI QdYP.YMX(strlit "rlp_encode_list_header")=Some header_price/\ YaI QdYP.YMX(strlit "rlp_encode_bytes")=Some Yldc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition after_header:=match buffer_tail with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
Definition choose:=match after_header with Seq p _=>p|_=>panLang.Skip end.
Definition publish:=match after_header with Seq _ p=>p|_=>panLang.Skip end.
Lemma tail_shape:buffer_tail=Seq YbI6(Dec(strlit "off")One(Var Local(strlit "hl"))(Seq choose publish)).
Proof. vm_compute;reflexivity. Qed.
Definition prefix_fee:N:=Eval vm_compute in length_price+header_price+3000.
Section Prefix.
Context {F:Type}.
Implicit Types s t u v e:state 64 F.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma piece s p n:mapped s ->(match QdKK.cell_body QdYP.YMX p with Some m=>m<=?n|None=>false end)=true ->work s p n.
Proof.
intros M Q;destruct(QdKK.cell_body QdYP.YMX p)as[m|]eqn:P;[|discriminate Q];apply N.leb_le in Q.
intros r t k E Nt W;exact(N.le_trans _ _ _(QdKK.Ykaf F _ _ _(QdYP.YlAq F)P s r t k M E Nt W)Q).
Qed.
Definition chosen s e hp payload:Prop:=mapped e/\YZ e/\be e=be s/\ (forall x w,x<>strlit "hl" ->x<>strlit "buf" ->x<>strlit "off" ->Ya s x w ->Ya e x w) /\ Ya e(strlit "buf")hp/\Ya e(strlit "off")(n2w(YkZ payload)) /\Yeh s e(w2n hp)(YkZ payload) /\ forall st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->YbJp e(w2n hp+(YkZ payload+w2n payload))st pad.
Theorem Ylde s hp fp sp payload T:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "payload")payload ->w2n payload+9<dimword 64 -> (forall e,chosen s e hp payload ->w2n hp+(YkZ payload+w2n payload)<=w2n Yy ->work e choose T) ->work s Y8t(T+prefix_fee).
Proof.
intros M P Ord Pay Size Next;destruct Yldd as(P1&P2&_).
refine(Q9R.work_most s _ _ _(QJe.flat_bind s _ _ _ _ _ length_price(T+(header_price+2500))_ _)_).
{ intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)s _ _ b l r _ M P1 En). }
2:{ change prefix_fee with(length_price+header_price+3000).
match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros b l r v z En Measure;pose proof En as(args&A&Lk&_).
cbn[extra.OPT_MMAP eval]in A;change(eval s(Var Local YwJ))with(FLOOKUP(locals s)(strlit "payload"))in A.
try change(lookup_kvar s Local YwJ)with(FLOOKUP(locals s)(strlit "payload"))in A.
try change(FLOOKUP(locals s)YwJ)with(FLOOKUP(locals s)(strlit "payload"))in A.
rewrite Pay in A;injection A as<-;rewrite(proj1 M)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(w& [= <-] &Arg& ->).
assert(Pure:@Y59 F(Yh guestFn_rlp_list_header_len)).
{ apply(YVf(arithmetic_function 4) (Yt3 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals l(dec_clock s))z _(proj1 M)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbHZ(set_locals l(dec_clock s))z payload v(proj1 M)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure M)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(_&_&BE&_).
match goal with|-QbT.Ybq ?st _ _=>set(a:=st)end.
assert(Ma:mapped a)by exact Mz.
assert(Ha:Ya a(strlit "hl")(n2w(YkZ payload)))by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(La:forall x w,x<>strlit "hl" ->Ya s x w ->Ya a x w).
{ intros x y Ne H;unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|exact H]. }
assert(Pa:Ya a(strlit "payload")payload)by(apply La;[discriminate|exact Pay]).
assert(Ga:globals a=globals s)by exact Gl.
assert(Mma:memory a=memory s)by exact Mem.
assert(Bea:be a=be s)by exact BE.
clearbody a;clear Measure Mz Mem Gl BE Data z En Lk Arg l.
unfold YbFZ.
refine(Q9R.work_most a _ _ _(QJe.flat_bind a _ _ _ _ _ 100(T+(header_price+2000))_ _)_).
{ intros b l0 r0 En;exact(YlBU(strlit "alloc")a _ b l0 r0 100(YKj F)Ma En). }
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
set(bytes:=YkZ payload+w2n payload).
assert(Add:eval a YbFY=Some(ValWord(n2w bytes))).
{ unfold YbFY;cbn[eval extra.OPT_MMAP];try change(lookup_kvar a Local(strlit "hl"))with(FLOOKUP(locals a)(strlit "hl"));try change(lookup_kvar a Local(strlit "payload"))with(FLOOKUP(locals a)(strlit "payload"));rewrite Ha,Pa.
change(Some(@ValWord 64(n2w(YkZ payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
intros b l0 r0 v z En Alloc;pose proof En as(args&A&L&_).
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as<-.
rewrite(proj1 Ma)in L.
assert(P1a:YaH a hp fp sp)by(unfold YaH;rewrite Ga;exact P).
destruct(YAE _ _ _ _(dec_clock a)z hp fp sp _(proj1 Ma)P1a Ord L Alloc)as(-> &Space&Pz&Oz&Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_&_&BE&_).
pose proof(YI _ _ _ _ Alloc Ma)as Mz.
destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(m& [= <-] &Key& ->).
destruct(Yd8(set_locals l0(dec_clock a))z(n2w bytes)_(proj1 Ma)Key Alloc)as(p&Gp&_&Limit&V&_&G).
injection V as<-.
assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YbHf payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
match goal with|-QbT.Ybq ?st _ _=>set(c:=st)end.
assert(Mc:mapped c)by exact Mz.
assert(Gc:globals c=globals a|+ (strlit "heap_ptr",ValWord(Qad.Yac hp(n2w bytes))))by exact G.
assert(Ac:YZ c)by(exists(Qad.Yac hp(n2w bytes)),fp,sp;split;assumption).
assert(Lc:forall x w,x<>strlit "buf" ->Ya a x w ->Ya c x w).
{ intros x y Ne H;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|exact H]. }
assert(Bc:Ya c(strlit "buf")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mmc:memory c=memory s)by(rewrite<-Mma;exact Mem).
assert(Bec:be c=be s)by(rewrite<-Bea;exact BE).
assert(Room:w2n hp+bytes<=w2n Yy)by lia.
clearbody c;clear Alloc Mz Mem G BE z En L Pz Key.
rewrite tail_shape.
assert(Hw:YkZ payload<=9)by(pose proof(YbHf payload);lia).
refine(Q9R.work_most c _ _ _(QJe.flat_seq c _ _(header_price+100) (T+1000)_ _)_);[| |lia].
{ refine(Q9R.work_most c _ _ _(QJe.flat_call c _ _ _ header_price(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l1 r1 En;exact(QdYf.body_at _(QdYP.YlAq F)c _ _ b l1 r1 _ Mc P2 En). }
intros u Header.
destruct(YbI7 c u hp payload(proj1 Mc)Bc(Lc(strlit "payload")payload ltac:(discriminate)Pa)ltac:(change(w2n Yy)with 2952790016 in Room;change(dimword 64)with 18446744073709551616;lia)Header)as(Lu&Gu&HF).
pose proof(YI _ _ _ _ Header Mc)as Mu;pose proof(evaluate_invariants _ _ _ _ Header)as(_&_&BEu&_).
refine(Q9R.work_most u _ _ _(QdYd.YOP u _ _ _ _(T+800)_)_).
2:{ match goal with|-?a<=_=>idtac end;assert(Q:YA(Dec(strlit "off")One(Var Local(strlit "hl"))panLang.Skip:prog 64)<=100)by(vm_compute;discriminate).
match goal with|-?a+_<=_=>change a with(YA(Dec(strlit "off")One(Var Local(strlit "hl"))panLang.Skip:prog 64))end;lia. }
intros off Eo;change(FLOOKUP(locals u)(strlit "hl")=Some off)in Eo;rewrite Lu,(Lc(strlit "hl")_ ltac:(discriminate)Ha)in Eo;injection Eo as<-.
match goal with|-QbT.Ybq ?st _ _=>set(e:=st)end.
assert(Me:mapped e)by exact Mu.
assert(Ch:chosen s e hp payload).
{ split;[exact Me|split;[apply(YbK5 c e);[symmetry;exact Gu|exact Ac]|split;[rewrite<-Bec;exact BEu|]]].
split.
{ intros x y N1 N2 N3 H;unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|].
rewrite Lu;apply Lc;[exact N2|apply La;[exact N1|exact H]]. }
split;[unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Bc|].
split;[unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[intros x Hx;change(memory e x)with(memory u x);rewrite<-Mmc;exact(HF x Hx)|].
intros st pad St Pd;unfold YbJp;change(globals e)with(globals u);rewrite Gu,Gc.
split;[exists(Qad.Yac hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|split;[exact Space|exact Limit]]|rewrite !FLOOKUP_UPDATE,Ga;auto]. }
refine(Q9R.work_most e _ _ _(QJe.flat_seq e _ _ T 100(Next e Ch Room)_)_);[|lia].
intros y Y;apply piece;[exact(YI _ _ _ _ Y Me)|vm_compute;reflexivity].
Qed.
End Prefix.
End QdrP.
Module QdrQ.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qa7y Q8l Q6H Qa82.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa83 Q6H QU QaS Qa8c.
Import SourceSemantics.
Import QyY Qa8d Qa8g Qa8k Qa7s Qa8L Qa8o Qrx Qt6 QqX.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qa7y Q8l Q6H Qa82.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa83 Q6H QU QaS Qa8c.
Import SourceSemantics.
Import QyY Qa8d Qa8g Qa8k.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qa7y Q8l Q6H Qa82.
Import alignment.
Import Qa83 Qa7s QqX Q8l.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qa7y Q8l Q6H Qa82.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa83 Q6H QU QaS Qa8c.
Import SourceSemantics.
Import QyY Qa8d Qa8g.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qa7y Q8l Q6H Qa82.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa83 Q6H QU QaS Qa8c.
Import SourceSemantics.
Import QyY Qa8d Qa8g.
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
Import QN QT QU QaM QJ QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QaN Qa7y Q8l Q6H Qa82.
Import alignment.
Import Qfe QaQ Qpy QZH Qa8Z Qar Qa83 Q6H QU QaS Qa8c.
Import SourceSemantics.
Import QyY Qa8d Qa8g.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe Qfe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import QN QT QU QQ QbT Qay.
Import List Lia Bool.
Import Qa8Z Qa83 QZH QdYd QdYc QJe Q9R QdYf.
Import Q6H QaS Qa8c QyY Qa8Z.
Import Qa7s QdrN QdrO.
Import Qa8p Qa8d Qa8o Qa8g QdrN QdrO QdrP.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition finish_code:=Yh guestFn__node_rlp_finish.
Definition finish_rest:=Seq(YvS 2 YI9)(Seq(YvS 3 YJG)Y8t).
Definition Yldf n:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "fr");panLang.Const(n2w n)]).
Lemma Yldg:finish_code=Dec(strlit "k")One(Yi3 0)(Dec(strlit "payload")One(Yldf 40)(Dec(strlit "cbuf")One(Yldf 24)(Dec(strlit "clen")One(Yldf 32)finish_rest))).
Proof. vm_compute;reflexivity. Qed.
Definition Yldh:N:=Eval vm_compute in match QdKK.cell_body QdYP.YMX(Seq(YvS 2 YI9)(YvS 3 YJG))with Some n=>n|None=>0 end.
Print Yldh.
Definition Yldi:N:=Eval vm_compute in YldY+Yldc+prefix_fee+2*Yldh.
Definition branch_fee:N:=Eval vm_compute in YldY+Yldc+prefix_fee+2*Yldh+3000.
Print branch_fee.
Section Branch.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma Yldj(e:state 64 F)frame floor st pad node buf offset child tag len: @YbJr F frame floor st pad node buf offset ->YbJy frame node child tag len ->YldX child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->mapped e ->YZ e ->YbJp e floor st pad ->holds frame(memory e) ->Ya e(strlit "k")(n2w 3) ->Ya e(strlit "node")node ->Ya e(strlit "buf")buf ->Ya e YMo(n2w(offset 0)) ->work e choose(YldY+Yldc+1000).
Proof.
intros Layout Reads Short Table M A W Own K Nd B Off.
change choose with(If(Cmp NotEqual(Var Local(strlit "k"))(panLang.Const(n2w 3)))YbI1 YbK6).
refine(Q9R.work_most e _ _ _(QdYc.flat_if e _ _ _(YldY+Yldc+800)_ _)_).
{ intros w G Z;exfalso;cbn[eval lookup_kvar]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as<-;apply Z;reflexivity. }
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros _ _ _;unfold YbK6.
refine(Q9R.work_most e _ _ _(QdYd.YOP e _ _ _ _(YldY+Yldc+600)_)_).
2:{ match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia. }
intros v V;cbn[eval]in V;injection V as<-.
match goal with|-QbT.Ybq ?st _ _=>set(start:=st)end.
assert(Q:Ya start(strlit "node")node/\Ya start(strlit "buf")buf/\Ya start(strlit "j")(n2w 0) /\Ya start YMo(n2w(offset 0))).
{ unfold start,Ya,YMo;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Q as(N1&B1&J1&O1).
refine(Q9R.work_most start _ _ _(QJe.flat_seq start _ _ YldY(Yldc+500)_ _)_);[| |lia].
- refine(Q9R.work_most start _ _ _(loop_work start frame floor st pad node buf offset child tag len 0 Layout Reads Short Table M A W Own ltac:(lia)N1 B1 J1 O1)_);vm_compute;discriminate.
- intros u U;apply piece;[exact(YI _ _ _ _ U M)|vm_compute;reflexivity].
Qed.
Theorem Yldk(s:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf:let width:=YbJu child tag len in let sz:=YbJw width 0 16 in mapped s ->YaH s hp fp sp ->YbD hp fp sp ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->sz+YnE vlen vf+9<dimword 64 ->eval s(Yi3 160)=Some(ValWord value) ->eval s(Yi3 168)=Some(ValWord vlen) ->Ypk s value vlen vf -> (forall m,holds frame m ->forall a,YbK7 node value vlen a ->m a=memory s a) ->Y3P frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w -> (forall i,i<16 ->ordinaryDomain(slot_address node i)) ->YbJy frame node child tag len ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(Yok(w2n pad)136) -> (forall i,i<16 ->YUy(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w/\w2n(len i)+136<dimword 64/\~cells frame(child i+n2w 24)%w) ->YldX child tag len ->work s finish_code branch_fee.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Short;set(count:=sz+YnE vlen vf).
rewrite Yldg.
refine(Q9R.work_most _ _(Yldi+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldi+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 3))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldi+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldi+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldi+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clen Eclen.
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 3) /\Ya entry YwJ(n2w 0)).
{ unfold entry,Ya,YwJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne&Ke&Pe).
unfold finish_rest.
refine(Q9R.work_most entry _ _ _(QJe.flat_seq entry _ _(Yldh+10) (YldY+Yldc+prefix_fee+Yldh+1100)_ _)_);[apply piece;[exact Me|vm_compute;reflexivity]| |vm_compute;discriminate].
intros m0 Ext.
rewrite evaluate_eqn in Ext;cbn[YvS evaluate_body eval lookup_kvar]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,m0))in Ext;rewrite evaluate_eqn in Ext;injection Ext as<-.
refine(Q9R.work_most entry _ _ _(QJe.flat_seq entry _ _(Yldh+10) (YldY+Yldc+1000+prefix_fee)_ _)_);[apply piece;[exact Me|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Scan.
rewrite evaluate_eqn in Scan;cbn[YvS evaluate_body eval lookup_kvar]in Scan;rewrite Ke in Scan;change(evaluate(YJG,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s entry node i Node Ne);reflexivity).
pose proof(YbKN entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(YbKO entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D&_&BE&_).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybg(strlit "node")YJG eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybg(strlit "k")YJG eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yi3 i)=eval s(Yi3 i))by(intro;apply(YPN s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Ypk mid value vlen vf)by(apply(Y3g s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YI _ _ _ _ Scan M)as Mm.
refine(Ylde mid hp fp sp(n2w count) (YldY+Yldc+1000)Mm _ Ord Measured _ _);[unfold YaH;rewrite G;exact Ptrs|rewrite C;exact Small|].
intros e(Mc&Ar&Be&Keep&Bf&Of&Un&Wk)Room;rewrite C in Room.
set(hw:=YkZ(n2w count))in*.
specialize(Wk st pad ltac:(rewrite G;exact StG)ltac:(rewrite G;exact Pg));rewrite C in Wk.
assert(Owned:holds frame(memory e)).
{ apply(holds_local frame(memory mid)(memory e));[intros a Live;apply Un;specialize(Outside a Live);lia|rewrite Mem;exact Own]. }
set(offset:=YbJw width hw).
assert(Layout:@YbJr F frame(w2n hp+(hw+count))st pad node hp offset).
{ apply(YbK0 frame(w2n hp+(hw+count))st pad node hp hw child tag len);try assumption.
- lia.
- apply YbKI;change(w2n hp+hw+sz<=w2n hp+(hw+count));unfold count;lia. }
apply(Yldj e frame(w2n hp+(hw+count))st pad node hp offset child tag len Layout Reads Short Table Mc Ar Wk Owned); [apply Keep;[discriminate|discriminate|discriminate|exact Km]|apply Keep;[discriminate|discriminate|discriminate|exact Nm]|exact Bf|exact Of].
Qed.
End Branch.
End QdrQ.
Module QdrR.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Q8l Qrx Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8g Qa8w Qrx.
Import Qa8L Qa7x QdYk.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8g Qa8L Qrx.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8g.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa83 Qa87 Q8l.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8g.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8g.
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
Import QN QT QU QaM QJ QbC Qaa QQ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7 QRl QaN Qa7z Qa7y Q8l Qa7x Qa81 Qa82 Q7u.
Import alignment.
Import Qa87 Qfe QaQ Qpy QZH Qa8Z Qar Qa8a Q7u Qa83 QU.
Import SourceSemantics.
Import Qa8d Qa8g.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import Qad QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe Qfe.
Import Qaa Qad QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import QN QT QU QQ QbT Qay.
Import List Lia Bool.
Import Qa8Z Qa83 QZH Qad QdYd QdYc QJe Q9R QdYf Qdr6.
Import Qa8a Qa8Z.
Import QdrN QdrO.
Import Qa8d Qa8g QdrN QdrO QdrP.
Import Qa8L Qa82 Q7u Qa8q Qa83 Qa8w QdrN QdrO QdrP QdrQ.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Yldl:N:=Eval vm_compute in 2*Yldc+fee 16000.
Definition Yldm:N:=Eval vm_compute in Yldl+prefix_fee+2*Yldh.
Definition Yldn:N:=Eval vm_compute in Yldm+3000.
Print Yldn.
Section Edge.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma Yldo:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma encoded(s:state 64 F)dest source size dst ptr len first b ls rt v z:mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->Ypk s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->QJ.entry_call s(strlit "rlp_encode_bytes") [dest;source;size]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Yeh s z(w2n dst) (YnE len first).
Proof.
intros Map D P Nn First Room Size En Exec;destruct En as(vs&A&L&_).
cbn[extra.OPT_MMAP]in A;rewrite D,P,Nn in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Map),Yldo in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Keys:Ya entry(strlit "dst")dst/\Ya entry(strlit "src")ptr/\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as(Dst&Src&Len).
assert(Obs:YbHi entry(strlit "src")len first).
{ unfold YbHi,Ypk in*;destruct((n2w 0<+len)%w);[cbn[eval];rewrite Src|];exact First. }
exact(proj2(YbHr entry z dst len first _ Map Dst Len Obs Room Size Exec)).
Qed.
Lemma after_shape:YbI1=DecCall(strlit "w")One(strlit "rlp_encode_bytes")[YbHv;Var Local(strlit "cbuf");Var Local(strlit "clen")](Seq(YbHw(strlit "w"))(If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w 1)))YbI0 YbKQ)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yldp(s u:state 64 F) :evaluate(YbHw(strlit "w"),s)=(None,u) ->memory u=memory s/\forall x,x<>strlit "off" ->FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
intro E;destruct(Yc5 _ _ _ _ E)as(v&_& ->);split;[reflexivity|].
intros x Nx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;apply Nx;symmetry;exact Bad|reflexivity].
Qed.
Lemma Yldq(e:state 64 F)tag:tag<>3 ->tag<8 ->mapped e ->Ya e(strlit "k")(n2w tag) -> (tag=1 \/forall u,mapped u ->memaddrs u=memaddrs e ->(forall x,x<>strlit "off" ->x<>strlit "w" ->FLOOKUP(locals u)x=FLOOKUP(locals e)x) -> (forall b ls rt v z,QJ.entry_call e(strlit "rlp_encode_bytes") [YbHv;Var Local(strlit "cbuf");Var Local(strlit "clen")]b ls rt ->evaluate(b,set_locals ls(dec_clock e))=(Some(panSem.Return v),z) ->memory u=memory z ->work u YbKQ(fee 14000))) ->work e choose Yldl.
Proof.
intros N3 Small M K Ext;destruct Yldd as(_&_&P3).
change choose with(If(Cmp NotEqual(Var Local(strlit "k"))(panLang.Const(n2w 3)))YbI1 YbK6).
refine(Q9R.work_most e _ _ _(QdYc.flat_if e _ _ _(2*Yldc+fee 15800)_ _)_);[|intros w G Z;exfalso|vm_compute;discriminate].
2:{ cbn[eval lookup_kvar]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as G.
destruct(bool_decide((n2w tag:word 64)=n2w 3))eqn:B;[|subst w;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
apply bool_decide_spec in B;apply(f_equal w2n)in B;rewrite !w2n_n2w,!N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);contradiction. }
intros _ _ _;rewrite after_shape.
refine(Q9R.work_most e _ _ _(QJe.flat_bind e _ _ _ _ _ Yldc(Yldc+fee 15500)_ _)_);[| |vm_compute;discriminate].
{ intros b l r En;exact(QdYf.body_at _(QdYP.YlAq F)e _ _ b l r _ M P3 En). }
intros b l r v z En Run.
match goal with|-QbT.Ybq ?st _ _=>set(c:=st)end.
assert(Mc:mapped c)by exact(YI _ _ _ _ Run M).
refine(Q9R.work_most c _ _ _(QJe.flat_seq c _ _ 100(Yldc+fee 15000)_ _)_);[apply QdYe.YlBl;[exact Mc|vm_compute;reflexivity]| |vm_compute;discriminate].
intros u Adv;pose proof(YI _ _ _ _ Adv Mc)as Mu;destruct(Yldp _ _ Adv)as(Mem&Loc).
assert(Lu:forall x,x<>strlit "off" ->x<>strlit "w" ->FLOOKUP(locals u)x=FLOOKUP(locals e)x).
{ intros x N1 N2;rewrite(Loc x N1);unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;apply N2;symmetry;exact Bad|reflexivity]. }
assert(Ku:Ya u(strlit "k")(n2w tag))by(unfold Ya;rewrite Lu by discriminate;exact K).
refine(Q9R.work_most u _ _ _(QdYc.flat_if u _ _ _(Yldc+fee 14500)_ _)_);[| |vm_compute;discriminate].
{ intros _ _ _;apply piece;[exact Mu|vm_compute;reflexivity]. }
intros w G Z;subst w;destruct Ext as[->|Ext].
{ exfalso;cbn[eval lookup_kvar]in G;rewrite Ku in G;cbn in G;discriminate G. }
refine(Q9R.work_most u _ _ _(Ext u Mu _ Lu b l r v z En Run Mem)_);[rewrite(proj2 Mu),(proj2 M);reflexivity|vm_compute;discriminate].
Qed.
Lemma Yldr(u:state 64 F)child tag len:mapped u ->eval u(Yi3 48)=Some(ValWord child) ->(child<>n2w 0 ->memory u child=panSem.Word tag) ->(child<>n2w 0 ->tag<>n2w 0 ->memory u(child+n2w 16)%w=panSem.Word len) -> (child<>n2w 0 ->tag<>n2w 0 ->w2n len<=YldL) ->work u YbKQ(fee 14000).
Proof.
intros M Ch Tag Len Short;rewrite actual_extension_ref.
refine(Q9R.work_most u _ _ _(QJe.flat_bind u _ _ _ _ _(fee 13000)100 _ _)_);[| |vm_compute;discriminate].
- intros b l r En;pose proof En as(vs&Args&_).
cbn[extra.OPT_MMAP]in Args;rewrite Ch in Args;destruct(eval u YbHv)as[dst|]eqn:Dst;[|discriminate Args].
assert(A2:extra.OPT_MMAP(eval u)[Yi3 48;YbHv]=Some[ValWord child;dst])by(cbn[extra.OPT_MMAP];rewrite Ch,Dst;reflexivity).
destruct(entered u(strlit "node_write_ref")_ b l r _ _ _ _(proj1 M)Ylda A2 En)as(-> & ->).
match goal with|-QbT.Ybq ?st _ _=>set(callee:=st)end.
assert(Cc:Ya callee(strlit "child")child)by reflexivity.
refine(YldW callee child(theWord(memory u child))M Cc(YbJi _)_).
intros c g n Hc Tg Ln Nz Tz;pose proof(eq_trans(eq_sym Cc)Hc)as Hd;injection Hd as<-;clear Hc.
change(memory u child=panSem.Word g)in Tg;rewrite(Tag Nz)in Tg;injection Tg as<-.
destruct(QdLN.loaded_word callee(strlit "child")child 16 _ Ln Cc)as(x&V&Lc);injection V as<-.
change(memory u(child+n2w 16)%w=panSem.Word n)in Lc;rewrite(Len Nz Tz)in Lc;injection Lc as<-;exact(Short Nz Tz).
- intros b l r v z En Run;apply QdYe.YlBl;[exact(YI _ _ _ _ Run M)|vm_compute;reflexivity].
Qed.
Theorem Ylds(s:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->holds frame(memory s) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(YnE clen cf)) ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->eval s(Yi3 48)=Some(ValWord child) -> (forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len) ->Y3P frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->YiR(cells frame)(Yok(w2n st)200) ->YiR(cells frame)(Yok(w2n pad)136) -> (YUy child tag len ->ordinaryDomain(child+n2w 16)%w/\w2n len+136<dimword 64/\~cells frame(child+n2w 24)%w) ->let count:=YnE clen cf+w2n(Y0F child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 -> ~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->(child<>n2w 0 ->tag<>n2w 0 ->w2n len<=YldL) ->work s finish_code Yldn.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Short.
rewrite Yldg.
refine(Q9R.work_most _ _(Yldm+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 2))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vpay:pay=ValWord(n2w(YnE clen cf))).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40(n2w(YnE clen cf))pay);[|exact Initial|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
assert(Vcbuf:cbuf=ValWord compact).
{ lazymatch type of Ecbuf with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact cbuf);[|exact Compact|exact Ecbuf]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst cbuf.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clv Eclv.
assert(Vclv:clv=ValWord clen).
{ lazymatch type of Eclv with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen clv);[|exact Length|exact Eclv]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clv.
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(YnE clen cf)) /\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
unfold finish_rest.
refine(Q9R.work_most _ _ _ _(QJe.flat_seq _ _ _(Yldh+10) (Yldl+prefix_fee+Yldh+1100)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Ext.
rewrite evaluate_eqn in Ext;cbn[YvS evaluate_body eval lookup_kvar]in Ext;rewrite K in Ext;change(evaluate(YI9,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yi3 48)=eval s(Yi3 48))by(apply(YPN s entry node 48 Node Ne);reflexivity).
destruct(YbKY entry mid(YnE clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured&Data).
destruct(Sources _ Own)as(_&Tg&Le0).
assert(W:Y2a entry child=Y0F child tag len)by(unfold Y2a,YbJh,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0&_&BE&_).
assert(Keep:forall key w,Ya entry key w ->framed key YI9=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybg key YI9 Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
pose proof(YI _ _ _ _ Ext M)as Mm.
refine(Q9R.work_most _ _ _ _(QJe.flat_seq _ _ _(Yldh+10) (Yldl+prefix_fee)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros after Skip.
rewrite evaluate_eqn in Skip;cbn[YvS evaluate_body eval lookup_kvar]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
refine(Ylde mid hp fp sp(n2w count)Yldl Mm _ Ord Measured _ _);[unfold YaH;rewrite G;exact P|rewrite C;exact Small|].
intros e(Mc&Ar&Be&Keep' &Bf&Of&Un&_)Room;rewrite C in Room.
set(hw:=YkZ(n2w count))in*.
assert(Stay:forall x w,x<>strlit "hl" ->x<>strlit "buf" ->x<>strlit "off" ->Ya entry x w ->framed x YI9=true ->Ya e x w).
{ intros x w N1 N2 N3 H Q;apply Keep';[exact N1|exact N2|exact N3|exact(Keep x w H Q)]. }
assert(Cp:Ya e(strlit "cbuf")compact)by(apply Stay;[discriminate|discriminate|discriminate|exact Co|reflexivity]).
assert(Lp:Ya e(strlit "clen")clen)by(apply Stay;[discriminate|discriminate|discriminate|exact Cl|reflexivity]).
assert(Np:Ya e(strlit "node")node)by(apply Stay;[discriminate|discriminate|discriminate|exact Ne|reflexivity]).
assert(Kp:Ya e(strlit "k")(n2w 2))by(apply Stay;[discriminate|discriminate|discriminate|exact K|reflexivity]).
assert(Owned:holds frame(memory e)).
{ apply(holds_local frame(memory mid)(memory e));[intros a Live;apply Un;specialize(Out a Live);lia|rewrite Mem;exact Own]. }
assert(De:memaddrs e=memaddrs s)by(rewrite(proj2 Mc),(proj2 M);reflexivity).
assert(Fir:Ypk e compact clen cf).
{ destruct((n2w 0<+clen)%w)eqn:Pos;[|unfold Ypk in*;rewrite Pos in*;exact First].
apply(Y3g s e _ _ _ De(eq_trans Be BE));[rewrite Un by(left;apply Low;reflexivity);rewrite Mem;reflexivity|exact First]. }
assert(Cur:eval e YbHv=Some(ValWord(hp+n2w hw)%w))by exact(YbHy e hp hw Bf Of).
assert(Lim:w2n hp+hw+128<dimword 64).
{ assert(Hb:hw<=9)by(unfold hw;pose proof(YbHf(n2w count));lia).
assert(w2n hp<=w2n Yy)by lia;change(w2n Yy)with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia. }
assert(KAt:w2n(hp+n2w hw)%w=w2n hp+hw)by(apply Yq;lia).
apply(Yldq e 2);[discriminate|reflexivity|exact Mc|exact Kp|right].
intros u Mu Du Lu b l r v z En Run Mz.
pose proof(encoded e YbHv(Var Local(strlit "cbuf")) (Var Local(strlit "clen")) (hp+n2w hw)%w compact clen cf b l r v z Mc Cur Cp Lp Fir ltac:(rewrite KAt;lia)CS En Run)as Un2;rewrite KAt in Un2.
assert(Kept:holds frame(memory u)).
{ apply(holds_local frame(memory e)(memory u));[intros a Live;rewrite Mz;apply Un2;specialize(Out a Live);unfold count in*;lia|exact Owned]. }
destruct(Sources _ Kept)as(ChildEq&Tg2&Ln2).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu by discriminate;exact Np).
apply(Yldr u child tag len Mu);[|intros _;exact Tg2|intros _ _;exact Ln2|exact Short].
rewrite(YPN s u node 48 Node Nu ltac:(rewrite Du;exact De)ChildEq);exact Ptr.
Qed.
Theorem Yldt(s:state 64 F)fr node hp payload compact clen cf value vlen vf:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->Ypk s compact clen cf ->Ypk s value vlen vf ->eval s(Yi3 48)=Some(ValWord value) ->eval s(Yi3 56)=Some(ValWord vlen) -> (forall a,YbI8 node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->w2n payload=YnE clen cf+YnE vlen vf ->YZ s ->work s finish_code Yldn.
Proof.
intros M Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Ar.
rewrite Yldg.
refine(Q9R.work_most _ _(Yldm+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros k Ek.
assert(Ek':k=ValWord(n2w 1))by(apply(YwA s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Ek]);subst k.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros pay Epay.
assert(Vpay:pay=ValWord payload).
{ lazymatch type of Epay with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Epay]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros cbuf Ecbuf.
assert(Vcbuf:cbuf=ValWord compact).
{ lazymatch type of Ecbuf with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 24 compact cbuf);[|exact Compact|exact Ecbuf]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst cbuf.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(Yldm+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros clv Eclv.
assert(Vclv:clv=ValWord clen).
{ lazymatch type of Eclv with eval ?st _=_=>eapply(YwA st(strlit "fr")fr 32 clen clv);[|exact Length|exact Eclv]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clv.
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Me:mapped entry)by exact M.
assert(Keys:Ya entry(strlit "node")node/\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload/\ Ya entry(strlit "cbuf")compact/\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne&K&Pa&Co&Cl).
unfold finish_rest.
refine(Q9R.work_most _ _ _ _(QJe.flat_seq _ _ _(Yldh+10) (Yldl+prefix_fee+Yldh+1100)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Ext.
pose proof(YbIU _ _ _ _(or_introl eq_refl)K Ext)as ->.
refine(Q9R.work_most _ _ _ _(QJe.flat_seq _ _ _(Yldh+10) (Yldl+prefix_fee)_ _)_);[apply piece;[assumption|vm_compute;reflexivity]| |vm_compute;discriminate].
intros mid Branch.
pose proof(YbIU _ _ _ _(or_intror eq_refl)K Branch)as ->.
destruct Ar as(h0&fp&sp&P&Ord).
refine(Ylde entry h0 fp sp payload Yldl Me P Ord Pa PS _).
intros e(Mc&_&_&Keep&_)_;apply(Yldq e 1);[discriminate|reflexivity|exact Mc|apply Keep;[discriminate|discriminate|discriminate|exact K]|left;reflexivity].
Qed.
End Edge.
End QdrR.
Module QdrS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT Qms QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QafB.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QsV QQ QaSd Qar QG QaSu QaTC QAr Qan.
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
Import QN QT QU QQ Qbe QaIw QaSv QcB Qar QJ QaSu Qan.
Import Parameters.
Import QaTD QAr QcT QaW QsV QaTC Qmf QJ QG Qe0 QaTi QdrM Qaez Qaf9 QafA QdrL.
Local Example first_checks:Yxj gLT gTop/\Yxj gTop gR3/\Yxj gR3 gR2/\Yxj gR2 gR1/\Yxj gR1 gR0/\ Yxj gR0 gFr/\Yxj gFr gMk/\forallb(Yrq mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:Ye1 gLT QG.entry_call=[YC5] /\Ye1 gTop QG.entry_call=[YdKJ] /\ Ye1 gR3 QG.entry_call=[rb3] /\Ye1 gR2 QG.entry_call=[rb2] /\Ye1 gR1 QG.entry_call=[rb1] /\ Ye1 gR0 QG.entry_call=[YbHO] /\Ye1 gFr QG.entry_call=[fr_dec] /\Ye1 gMk QG.entry_call=[FB] /\ Ye1 sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Yxj mW mS/\Yxj mS mF/\Yxj mF mCh/\Yxj mCh mK/\Yxj mK mR/\Yxj mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:Ye1 mS QG.entry_call=[scan_seq] /\Ye1 mF QG.entry_call=[YdOS] /\ Ye1 mCh QG.entry_call=[YdOR] /\Ye1 mK QG.entry_call=[k_dec] /\ Ye1 mR QG.entry_call=[YhW] /\Ye1 mL QG.entry_call=[YSr].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition typed_fill_entry {F}(e:state 64 F):=exists h node,mapped e/\YZ e/\Ya e(strlit "node")node/\ typed_encoding_root e h node/\Yb5 e YcZ YcY YG.
    Definition typed_root_entry {F}(e:state 64 F):=exists h node,Ya e(strlit "node")node/\typed_encoding_root e h node.
End QdrS.
Module QdrT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import Qbq QQ QT Qms Qqu QJ Qnm.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qaf QaM.
Import Parameters.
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
Import QN QT QU Qbe QaIw Qa8P.
Import QaT8 QaTd QaTY QaTN QRE QaSz Qa7t Qtr Qo6 Qar QgX QgS Qa8L QAr Qc0 QQ Qdr9 QdrI QdrH Qdr8.
Import ProtectedGlobal Qp0.
Import Qa8M Qms QJ Qaf9.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Import panLang.
Import Qbq QQ QT Qms Qqu QJ Qnm.
Import Ast.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
Import Qa8h Qo6 QgS.
Import Qa8L Qa8N Qa8y Qa91 Qa8M QdYk.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
Import Qa8L.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import Qa83.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qds QeC Qhc Qfo QmY QnR Qrl Qqj.
Import Lia List.
Import Base Classical.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import SourceSemantics.
Import QbT QaP QeQ QU Qay QbM QT QN QQ Qds QA0 QCE QrN QDr Qrl QnR Qqj QBr Qt1.
Import QrN Q8A.
Import IRBackCapDecoderItems Qab Q7t.
Import QaQ Q23 QAr QAT.
Import alist finite_map.
Import QdYX QnR Qqj Qbe.
Import QbIt Qbe QAT Q23 QdYX QJe QQ Q9R QdYa Qat QdYb QbX.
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
Import QN QT QU QQ QbT Qay.
Import List Lia Bool.
Import Qa83 QZH QdYd QdYc QJe Q9R QdYf Qdr6.
Import QdrN QdrO.
Import QdrN QdrO QdrP.
Import Qa8L Qa83 QdrN QdrO QdrP QdrQ.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
Import Qa8h Qa8N Qa8M Qo6 QgS.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import QaQ Qpy QZH Qp0 Qar Qa83 QU.
Import SourceSemantics.
Import Qa8h Qa8N Qa8M Qo6 QgS.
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
Import QN QT QU QaM QJ QQ Qbq.
Import Parameters SourceSemantics.
Import ProtectedGlobal Qbq.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX QbY Qbe Qr7.
Import alignment.
Import Qa83 Qa8L Qa8M Qo6 QgS QAr QRE Qsr Qp0 Qa91 Qa8y Qa8N Qtr Qqu Qms Qa7t Qdr6 Qdr8 QdrH QdrL QdrN QdrO QdrP QdrQ QdrR.
Import ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Definition Yldu(m:YxU) (node:word 64):Prop:= (m node=panSem.Word(n2w 2) ->theWord(m(node+n2w 48)%w)<>n2w 0 ->w2n(theWord(m(theWord(m(node+n2w 48)%w)+n2w 16)%w))<=Qdr6.YldL) /\ (m node=panSem.Word(n2w 3) ->forall i,i<16 ->Ylm m node i<>n2w 0 ->w2n(theWord(m(Ylm m node i+n2w 16)%w))<=Qdr6.YldL).
Lemma Yldv {F}(s:state 64 F)h hp live kinds node:YdA s h hp live kinds ->indexed_node_data s h live kinds ->live node ->Yldu(memory s)node.
Proof.
intros(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_)(_&Cache&_)In.
destruct(Graph node In)as(Tag&Edges).
split.
- intros Two Nz;rewrite Two in Tag;destruct(kinds node);try(apply(f_equal w2n)in Tag;vm_compute in Tag;discriminate Tag).
cbn[YET]in Edges;destruct Edges as[Zero|Live];[contradiction|exact(proj2(proj2(Cache _ Live)))].
- intros Three i Lt Nz;rewrite Three in Tag;destruct(kinds node);try(apply(f_equal w2n)in Tag;vm_compute in Tag;discriminate Tag).
cbn[YET]in Edges;destruct(Edges i Lt)as[Zero|Live];[contradiction|exact(proj2(proj2(Cache _ Live)))].
Qed.
Theorem Yldw {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdP4=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YrN,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,YkH u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YK8 u fr node/\Yldu(memory u)node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YAV]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YAV]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)YbB=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbB)by exact(YeO YbB(YrN,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbB in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[YAV]in Top.
assert(Top0:Ya(dec_clock w)YbB fr0)by exact Top.
pose proof(YwA _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=Ynl(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(Ynl(kinds n)))by(apply(YwA _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(Ynl(kinds n))))in Scan.
assert(K:Ya en YbB fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(Ynl(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:YkH en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(Ycfl en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YAV]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeO(strlit "nd")(YrN,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- split;[exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du)|exact(Yldv u h hp live kinds n Pu' Tu Inn)].
Qed.
Definition call_fee:N:=Eval vm_compute in Yldn+100.
Lemma finish_known:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(finish_code,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yldx:Yzx=panLang.Call(Some(None,None))(strlit "_node_rlp_finish")[Var Local(strlit "top");Var Local(strlit "nd")].
Proof. vm_compute;reflexivity. Qed.
Section Row.
Context {F:Type}.
Local Abbreviation work:=(@QbT.Ybq F).
Lemma Yldy(s:state 64 F)fr node:mapped s ->Ya s YbB fr ->Ya s(strlit "nd")node ->YbKj s fr node ->Yldu(memory s)node ->work s Yzx call_fee.
Proof.
intros Map Top Nd(hp&fp&scratch&st&pad&child&tag&len&value&vlen&vf&P&Ord&StG&Pg&Tag&Initial&Small&Ptr&Len&Pm&Lm&First&Below&Size&C8&C16&Table&Reads&As&Ap&Rs&Rp&St&Pad&Hash) (_&Short).
rewrite Yldx;refine(Q9R.work_most s _ _ _(QJe.flat_call s _ _ _ Yldn(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,YbB in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKB(memory s)node child tag value vlen).
refine(Q9R.work_most entry _ _ _(Yldk entry frame fr node hp fp scratch st pad child tag len value vlen vf Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First ltac:(intros m H a Source;apply H;right;left;exact Source) (YbKD _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table(YbKC _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash _)_);[|vm_compute;discriminate].
intros i Lt Nz Tz;destruct(Reads i Lt)as(Slot&Sub);destruct(Sub Nz)as(_&Sub2);pose proof(Short Tag i Lt)as X;unfold Ylm in X;rewrite Slot in X;cbn[theWord]in X;specialize(X Nz);rewrite(Sub2 Tz)in X;exact X.
Qed.
Lemma Yldz(s:state 64 F)fr node:mapped s ->Ya s YbB fr ->Ya s(strlit "nd")node ->YbKc s fr node ->Yldu(memory s)node ->work s Yzx call_fee.
Proof.
intros Map Top Nd(hp&fp&scratch&st&pad&compact&clen&cf&child&tag&len&P&Ord&StG&Pg&Kind&Pay&Comp&Len&First&Before&Ptr&Pm&Tag&Length&Outside&As&Ap&Rs&Rp&St&Pad&Digest&Small&Size&C8&C16) (Short&_).
rewrite Yldx;refine(Q9R.work_most s _ _ _(QJe.flat_call s _ _ _ Yldn(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,YbB in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbKb(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w/\m child=panSem.Word tag/\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite<-Tag,<-Length;repeat split;apply H;left;unfold YbKa;cbn;auto. }
apply(Ylds entry frame fr node hp fp scratch st pad compact clen cf child tag len Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16).
intros Nz _;pose proof(Short Kind)as X;rewrite Ptr in X;cbn[theWord]in X;specialize(X Nz);rewrite Length in X;exact X.
Qed.
Lemma Yle0(s:state 64 F)fr node:mapped s ->Ya s YbB fr ->Ya s(strlit "nd")node ->YbIZ s fr node ->YZ s ->work s Yzx call_fee.
Proof.
intros Map Top Nd(hp&payload&compact&clen&cf&value&vlen&vf&Hp&Fit&Tag&Pay&Comp&Cl&CF&VF&Ptr&Len&Pm&Lm&Sep&Before&CS&VS&PS&Sum)Ar.
rewrite Yldx;refine(Q9R.work_most s _ _ _(QJe.flat_call s _ _ _ Yldn(or_intror eq_refl)_)_);[|vm_compute;discriminate].
intros b l r En.
assert(Args:extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some[ValWord fr;ValWord node]).
{ unfold Ya,YbB in Top;unfold Ya in Nd;cbn[extra.OPT_MMAP eval lookup_kvar];rewrite Top,Nd;reflexivity. }
destruct(entered s(strlit "_node_rlp_finish")_ b l r _ _ _ _(proj1 Map)finish_known Args En)as(-> & ->).
match goal with|-QbT.Ybq ?st _ _=>set(entry:=st)end.
assert(Keys:Ya entry(strlit "fr")fr/\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval entry(Yi3 i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yi3;cbn[eval];rewrite(Ybj entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
exact(Yldt entry fr node hp payload compact clen cf value vlen vf Map Hp Fit(proj2 Keys) (proj1 Keys)Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Ar).
Qed.
Definition scan_price:N:=Eval vm_compute in match QdKK.cell_body QdYP.YMX YrN with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match QdKK.cell_body QdYP.YMX YL8 with Some n=>n|None=>0 end.
Print scan_price.
Print push_price.
Definition arm_fee:N:=Eval vm_compute in N.max push_price(call_fee+300).
Definition short_row:N:=Eval vm_compute in scan_price+arm_fee+2000.
Print short_row.
Lemma row_shape:YhW=Dec(strlit "nd")One YdP4(Dec(strlit "k")One k_read(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0)) (Seq YrN(If Yb77 YL8 YW7))))).
Proof. vm_compute;reflexivity. Qed.
Definition Yle1:=match YW7 with Seq _ p=>p|_=>panLang.Skip end.
Lemma Yle2:YW7=Seq Yzx Yle1.
Proof. vm_compute;reflexivity. Qed.
Theorem row_work(w:state 64 F)h live kinds sp fr rest:loop_inv w h live kinds ->YkH w sp(fr::rest) ->work(dec_clock w)YhW short_row.
Proof.
intros I Pk;pose proof I as(M&Ar&_).
assert(M0:mapped(dec_clock w))by exact M.
assert(A0:YZ(dec_clock w))by exact Ar.
rewrite row_shape.
refine(Q9R.work_most _ _(scan_price+arm_fee+2000)_ _ _);[|vm_compute;discriminate].
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(scan_price+arm_fee+1800)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vnd En.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(scan_price+arm_fee+1600)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vk Ek.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(scan_price+arm_fee+1400)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vc Ec.
refine(Q9R.work_most _ _ _ _(QdYd.YOP _ _ _ _ _(scan_price+arm_fee+1200)_)_);[|match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
intros vf Ef.
cbn[eval]in Ec,Ef;injection Ec as<-;injection Ef as<-.
match goal with|-QbT.Ybq ?st _ _=>change st with(pre_scan(dec_clock w)vnd vk)end.
assert(Mp:mapped(pre_scan(dec_clock w)vnd vk))by exact M.
refine(Q9R.work_most _ _ _ _(QJe.flat_seq _ _ _(scan_price+10) (arm_fee+1000)_ _)_);[apply piece;[exact Mp|vm_compute;reflexivity]| |lia].
intros u Scan;pose proof(YI _ _ _ _ Scan Mp)as Mu.
refine(Q9R.work_most u _ _ _(QdYc.flat_if u _ _ _ arm_fee _ _)_);[| |match goal with|-?a+_<=_=>assert(Q:a<=100)by(vm_compute;discriminate)end;lia].
{ intros _ _ _;apply piece;[exact Mu|vm_compute;reflexivity]. }
intros _ _ _.
rewrite Yle2.
refine(Q9R.work_most u _ _ _(QJe.flat_seq u _ _ call_fee 200 _ _)_);[| |vm_compute;discriminate].
2:{ intros y Y;apply piece;[exact(YI _ _ _ _ Y Mu)|vm_compute;reflexivity]. }
assert(Pp:YkH(pre_scan(dec_clock w)vnd vk)sp(fr::rest)).
{ destruct Pk as(G&Low&Top&Links);split;[exact G|split;[exact Low|split;[|exact Links]]].
cbn[YAV]in*;unfold pre_scan,YbB,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
pose proof(YbId _ u sp fr rest(proj1 Mp)Pp Scan)as Pu.
destruct(Yldw w u h live kinds vnd vk I En Ek Scan sp fr rest Pu)as(node&Nd&D&Links).
pose proof Pu as(_&_&Top&_);cbn[YAV]in Top.
destruct D as[D|[D|D]].
- apply(Yle0 u fr node Mu Top Nd D).
assert(Q:arena_check walk_helpers YrN=true)by(vm_compute;reflexivity).
exact(YwS _ YbHJ _ Q(pre_scan(dec_clock w)vnd vk)u None Mp A0 Scan Logic.I).
- exact(Yldz u fr node Mu Top Nd D Links).
- exact(Yldy u fr node Mu Top Nd D Links).
Qed.
End Row.
End QdrT.
Module QdrU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QRE.
Import QaSz Qr9 Qdr8 QaTk.
Definition typed_root_handle {F}(s:state 64 F)h:=exists hp root live kinds,YdA s h hp live kinds/\indexed_node_data s h live kinds/\memory s h=Word root/\YfX live root.
End QdrU.
Module QdrV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QafC QJ QcT Qav QG QT QN SiteTracker QU Qe0 Qjy Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QafF.
Local Definition fill_marker(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _) =>bool_decide(f=strlit "scratch_mark") &&bool_decide(g=strlit "scratch_alloc") |_=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:forallb(Yrq fill_marker fill_name)(functions guestAst)=true/\ forallb(YaD(Yiw fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw fill_marker(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma node_entry {F}(s:state 64 F)f body ls sh key node:code s=Yi ->FLOOKUP Yi f=Some([(strlit "node",One)],(body,sh)) ->QJ.entry_call s f[Var Local key]body ls sh ->Ya s key node ->Ya(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(Yo1 _ _ _ _ _ _ _ _ _[ValWord node]C Decl En ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_& ->);reflexivity.
Qed.
Import QaTk QaTi QdrU QdrM.
Corollary fill_origin_layout {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\node<>n2w 0/\ Ya en(strlit "node")node/\Yj en=Yj root/\ (typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(YdPY start en C At)as(root&h&node&Visit&Handle&Domain&Cell&Live&Local&Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp&rootnode&nodes&kinds&Pool&Data&Read&Child).
rewrite Cell in Read;injection Read as<-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root(Yj en)h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.
End QdrV.
Module QdrW.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaTk QWU QAr QaSz Qr9 QaQ QdrU Qdr8 QaTl.
Definition indexed_root_fields {F}(s:state 64 F)h:=exists root live kinds,memory s h=Word root/\YfX live root/\holds(Ylx kinds live)(memory s) /\ indexed_node_data s h live kinds.
Theorem join_indexed_root_fields {F}(s:state 64 F)h:Y98 s h ->indexed_root_fields s h ->typed_root_handle s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Hp&Out&Dst&Room&Low&Dlow&High& (Root&Sec) &Blocks&Graph&Valid&Paths&Height) (r&nodes&tags&R&Vr&TypedGraph& (Value&Cache&Edges)).
rewrite Root in R;injection R as<-.
set(both:=fun n=>live n/\nodes n).
assert(K:forall n,both n ->kinds n=tags n).
{ intros n(A&B);pose proof(proj1(Graph n A))as T;pose proof(proj1(TypedGraph n B))as U;rewrite T in U.
destruct(kinds n), (tags n);try reflexivity;discriminate. }
assert(G:holds(Ylx kinds both)(memory s)).
{ intros n I;destruct I as(A&B);destruct(Graph n A)as(Tag&L);destruct(TypedGraph n B)as(_&R).
split;[exact Tag|];rewrite<-(K n(conj A B))in R;unfold YET in*;destruct(kinds n);try exact Logic.I.
- apply YcgF;assumption.
- intros i LT;apply YcgF;auto. }
exists hp,root,both,kinds;split.
- exists out,dst,sec;split;[exact Hp|split;[exact Out|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact Dlow|split]]]]]].
+intros n I;apply High,I.
+split;[exact Sec|split].
*split;[intros n I;exact(proj1 Blocks n(proj1 I))|intros a b A B;exact(proj2 Blocks a b(proj1 A)(proj1 B))].
*split;[exact G|split].
-- intros n I P;destruct(Paths n(proj1 I)P)as(key&len&Ptr&Len&V&Apart).
exists key,len;split;[exact Ptr|split;[exact Len|split;[exact V|]]].
intros a Cell(c&C&Bound);apply(Apart a Cell);exists c;exact(conj(proj1 C)Bound).
-- intros n I;exact(Height n(proj1 I)).
- split;[|exact(conj Root(YcgF live nodes root Valid Vr))].
split;[intros n off I Eq;rewrite(K n I)in Eq;exact(Value n off(proj2 I)Eq)|split].
+intros n I;exact(Cache n(proj2 I)).
+intros n I;rewrite(K n I);exact(Edges n(proj2 I)).
Qed.
End QdrW.
Module QdrX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaL0 QaL3 QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QaL3 QaP1 Qae.
Import QaTl QgV QdrW QaTm.
Definition matched_builder_result {F}(s:state 64 F)hdr lower:=forall h head post,Yn s h ->w2n hdr<=w2n h ->YcIT head h ->YcX3 head hdr h ->reached(Yh guestFn_build_mpt_indexed)s YtR head ->Ya head(strlit "i")(n2w 0) -> (forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key) -> (forall a,w2n a+8<=w2n h ->memory head a=memory s a) ->evaluate(YtR,head)=(None,post) ->lower<=clock post ->indexed_root_fields post h.
End QdrX.
Module QdrY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QgV Qii QaTm Qis QdrX QaTt.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y7Q entry mark arr n ->(0<n ->YyM start hdr arr) ->matched_builder_result entry hdr lower.
End QdrY.
Module QdrZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QY QaL0 Quz QaL3.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qd0 QaP1 QaPS Qai.
Import Qii Qaw Qah Qae QaM QaTl Qis QaTt QfN QaS8 QaL0 QAr QcQ QdrW QdrY QaTv.
Definition descriptor_row_results {F}(start:state 64 F)hdr lower:=forall row t h arr n i,reached QG.entry_call start YhA row ->YcX3 row hdr h ->indexed_root_fields row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->YoT row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(YhA,row)=(None,t) ->lower<=clock t ->indexed_root_fields t h/\YoT t arr h n.
Lemma empty_index_root_fields {F}(s:state 64 F)h:YcIT s h ->indexed_root_fields s h.
Proof.
intros(_&_&_&_&_&_&_&_&_&Root&_);exists(n2w 0),(fun _:word64=>False),(fun _:word64=>leaf_block).
split;[exact Root|split;[left;reflexivity|split;[intros n[]|split;[intros n off[]|split;intros n[]]]]].
Qed.
Theorem descriptor_rows_build input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->descriptor_row_results start hdr lower ->descriptor_builder_results start hdr lower.
Proof.
intros D start Prior Saved RowResult entry mark arr n Enter Call Order h head t Hp Low Owned Inv Loc I0 Keys Old Loop End.
pose proof Call as(H&_&_&Bound&Room&_);unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
destruct(YcgX entry head mark arr n Call Keys Old)as(Arr&Count&V).
pose proof(reached_trans _ _ _ _ _ _ Enter Loc)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ycd1 start mark hdr lower M(Yaa _ _ _ D)Low Prior Saved)as Writes.
assert(All:forall fuel s,clock s=fuel ->reached YtR head YtR s ->YcX3 s hdr mark ->indexed_root_fields s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoT s arr mark n ->evaluate(YtR,s)=(None,t) ->indexed_root_fields t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfU YhA eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YcfC input ctxt s0 k(dec_clock s)hdr arr D M(Yaa _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu&Vu).
destruct Tree as(Graph&Tab&Hm);pose proof(YcXj input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybg(strlit "slice_arr")YhA eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybg(strlit "n")YhA eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv(empty_index_root_fields head mark Owned)Arr Count V Loop).
Qed.
End QdrZ.
Module Qdra.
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
Import QN QT Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaIw.
Import QaTk QaTl QaSw QgL QaT0 QAr QaL9 QaQ Qsr QdrU QdrW Qdr6 QaTy.
Theorem frame_high_root_fields {F}(s t:state 64 F)h:typed_root_handle s h ->(forall a,w2n h<=w2n a ->memory t a=memory s a) ->indexed_root_fields t h.
Proof.
intros(hp&root&live&kinds& (_&_&_&H&_&_&_&_&_&High&_&Blocks&Graph&_) & (V&C&E) &R&In)W.
pose proof(w2n_lt hp)as Limit.
assert(Fit:forall n off,live n ->off+8<=Yc6(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I B;pose proof(proj1 Blocks n I);pose proof(High n I);apply W;rewrite Yq by lia;lia. }
assert(G:forall a,Y4A kinds live a ->memory t a=memory s a).
{ intros a(n&I&Edge);pose proof(proj1 Blocks n I);pose proof(High n I);destruct(YcIu(kinds n)n a ltac:(lia)Edge);apply W;lia. }
exists root,live,kinds;split;[rewrite W by lia;exact R|split;[exact In|split;[exact(holds_local(Ylx kinds live)(memory s)(memory t)G Graph)|]]].
split.
- apply(holds_local(YTG h kinds live)(memory s)(memory t));[|exact V];intros a Cell.
destruct(YcfG _ _ _ Cell)as(n&off&I& -> &Room&_);exact(Fit n off I Room).
- split.
+apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact C];intros a(n&I& ->);apply Fit;[exact I|pose proof(YkQ(kinds n));lia].
+intros n I;specialize(E n I);destruct(kinds n)eqn:K;try exact E.
*rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
*intros i B;unfold Ylm;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qdra.
Module Qdrb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT Quz QFS QaL3 QbX Qgh QaT.
Import SourceSemantics.
Import QaTz.
Local Opaque guestAst Yi evaluate.
Import QaTy QaTl QfN QaTk QgL Qhu Qdra QdrW QdrU.
Theorem indexed_row_descriptor_frame {F}(row st:state 64 F)h arr dst i n:code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord dst) ->w2n dst+16<=w2n arr ->w2n arr+16*n<=w2n h ->YoT row arr h n ->typed_root_handle row h ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->indexed_root_fields st h/\YoT st arr h n/\globals st=globals row.
Proof.
intros C Ix Key Low Room V Graph(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
inversion SeqEdge;subst;destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D0:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM entry z dst i val C D0 W ltac:(pose proof(w2n_lt arr);lia)Run)as(width&Limit&_&G&Mem).
assert(Older:forall a,w2n arr<=w2n a ->memory z a=memory row a)by(intros;apply Mem;right;lia).
split;[apply(frame_high_root_fields row _ h Graph);intros;apply Older;lia|].
split;[|exact G].
intros j J;destruct(V j J)as(ptr&len&P&L&R);exists ptr,len.
change(memory z(arr+n2w(16*j))%w=Word ptr/\memory z(Ynm arr j)=Word len/\(Yni h ptr len/\len<>n2w 0)).
unfold Ynm in*;rewrite !Older by(rewrite Yq;pose proof(w2n_lt h);lia);auto.
Qed.
End Qdrb.
Module Qdrc.
Import QaTw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QvA Quz QaL3 QaOn QaOm QcN Qah QG Qaw QaKu.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdi QaA Qa6P Qak QaOx QaOl QaL5 QaZ QbC.
Local Opaque guestAst Yi evaluate.
Import QaP0.
Import QaTv QaTx QaTz QaTl QgL QaTk QaOw QaOm QdrZ Qdrb QdrW QdrU QaU0.
Definition tracked_descriptor_setter_effect `{pair_check:DescriptorPairCheck} {F}(start:state 64 F)lower:=forall s t h hdr arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->typed_root_handle s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(Yni h ptr len/\len<>n2w 0) ->Yhv s arr h n ->w2n arr+16*n<=w2n h ->w2n hdr<=w2n h -> (exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->YcX0 s ->YcO s hdr ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->indexed_root_fields t h/\Yhv t arr h n.
Definition descriptor_setter_effect {F} := @tracked_descriptor_setter_effect Ycgd F.
Theorem descriptor_rows_via_setter input ctxt s0 k hdr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in descriptor_setter_effect start lower ->descriptor_row_results start hdr lower.
Proof.
intros D start Effect row t h arr n i Seen(Graph&Tr&Hr)Fields Ar Count Ix LT Bound Low Room Values(key&Key&Safe)Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(YcIg _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya5 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]YhA row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YcWj input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(YcX1 input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(YcWi start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbP _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C Yb27 Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkD;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values(join_indexed_root_fields row h Graph Fields)Path)as(Fst&Vst&Gl).
destruct(YcWz start row YhA M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycgg st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcWk st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(Yc5 _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h hdr arr n ptr len v Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Low Ord Order T Call Time).
Qed.
End Qdrc.
