From Candidate Require Import ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0010 ProofBatch0023 ProofBatch0045 ProofBatch0054 ProofBatch0049 ProofBatch0057 ProofBatch0024 ProofBatch0011 ProofBatch0055 ProofBatch0036 ProofBatch0026 ProofBatch0025 ProofBatch0012 ProofBatch0013 ProofBatch0081 ProofBatch0058 ProofBatch0035 ProofBatch0039 ProofBatch0034 ProofBatch0067 ProofBatch0061 ProofBatch0041 ProofBatch0063 ProofBatch0078 ProofBatch0066 ProofBatch0040 ProofBatch0038 ProofBatch0028 ProofBatch0056 ProofBatch0077 ProofBatch0029 ProofBatch0046 ProofBatch0065 ProofBatch0032 ProofBatch0059 ProofBatch0074 ProofBatch0064 ProofBatch0005 ProofBatch0076 ProofBatch0062 ProofBatch0051 ProofBatch0073 ProofBatch0047 ProofBatch0037 ProofBatch0008 ProofBatch0075 ProofBatch0019 ProofBatch0071 ProofBatch0060 ProofBatch0069 ProofBatch0052 ProofBatch0053 ProofBatch0044 ProofBatch0050 ProofBatch0020 ProofBatch0042 ProofBatch0043 ProofBatch0079 ProofBatch0068 ProofBatch0072 ProofBatch0070 ProofBatch0080 ProofBatch0017 ProofBatch0015 ProofBatch0030.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require extra list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith.
From InitE.Baseline Require Submission.
Module QbBA.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import Qh6 QQ QbQ Qaa QC2 QA9 QgH Qaj Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import QfP Qa5A Qd8.
Lemma YfAI {F}(s t:state 64 F)child rec ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros M Ev Cur Quiet Run.
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same.
pose proof(f_equal snd Same:globals before=globals s)as Gt;split.
+exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "cur_cont"))Gt)Cur).
+exact(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt).
- pose proof(Yd8x s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(YNU st u child rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
assert(K:FLOOKUP(globals u)(strlit "journal_n")=FLOOKUP(globals st)(strlit "journal_n")).
{ refine(YbU _ _(YbM _ 5)YnY _ st u _(proj1 Mst)Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Before;change(Yx before=Yx u)in Before;injection Before as Bm Bg.
rewrite Bg;split;[exact Cu|exact(eq_trans K(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))]. }
destruct Pre as(R&K);destruct(YLE _ _ _ _ R Tail)as(Gl&Writes).
injection End as Mt Gt;now rewrite Gt,Gl.
Qed.
Definition YfAJ {F}(s:state 64 F)rec:=exists w,Yl s rec 24=panSem.Word w/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem YfAK {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YfAJ s rec ->YfAJ t rec.
Proof.
intros M Empty Ev Cur Fr Gap Q Run(w&At&Key).
destruct(Yd8z _ _ _ _ _ M Empty Ev Cur Fr Gap Q Run)as(_&Keep).
pose proof(YfAI _ _ _ _ _ M Ev Cur Q Run)as Journal.
exists w;split;[|exact(eq_trans Journal Key)].
unfold Yl in*;rewrite Keep;[exact At|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq;assert(i<=192)by(repeat destruct In as[<-|In];try contradiction;lia).
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbBA.
Module Qk1.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qh6 QdX QQ QbQ QA9 QdI QgH Qab QbP.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QbF QfP Qa5A QdI Qab.
Local Opaque evaluate Yi guestAst.
Import QaV Qap QbB4 QfP Qcu Qag.
Example prologue_keeps_active_pair:keeps_key(strlit "ev")YnL prologue=true/\keeps_key(strlit "cur_cont")YnL prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Y4x {F}(s t:state 64 F)ev rec a ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Yfq ev rec a -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\memory t a=memory s a.
Proof.
intros M Empty Ev Cur Fr Gap Away Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\memory before a=memory s a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z), (Keep en z _ Site Entry B Logic.I),(f_equal memory Entry:memory en=memory s);exact(conj(proj2(Bind _ B))eq_refl).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[]eq_refl Mst Em V R Fr Gap Loc Hand)as(_&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u), (Safe a Away),(f_equal memory Hst:memory st=memory z),(Keep en z _ Site Entry B eq_refl),(f_equal memory Entry:memory en=memory s);auto. }
destruct Pre as(R&Word);destruct(YLE _ _ _ _ R Tail)as(G&W).
rewrite(f_equal globals End:globals t=globals last),(f_equal memory End:memory t=memory last),G.
split;[exact R|];destruct W as[->|(_&Safe)];[exact Word|rewrite Safe by exact(proj2 Away);exact Word].
Qed.
End Qk1.
Module Qlz.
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
Import QG QJ QT QN Qap QaH QaG Qab Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaP Qbp Qj5 QiB QRZ Qdg Qaj QbF.
Definition YfAL {F}(start:state 64 F)lower:=forall s en fin ev rec v,reached QG.entry_call start preparation s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s Ya4 en ->Yx en=Yx s ->evaluate(Ya4,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->YfA5 en fin ev.
Import Qdx.
End Qlz.
Module Q2A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZa QaEp Qv7 Qbf Qdb Qdg Qdx QbK QZJ Qch Qap Qea QaK Qam QZ QU Qcu Qag QJ Qaf Qac QQ QN QT Qc9 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Import Qar6 Qad7 Qaa QaG Qad8 QdT Qkj QbF.
Definition YfAM(ev a:word 64):=exists i,List.In i[24;32;40] /\ a=(ev+n2w i)%w.
Definition YfAN(ev a:word 64):=YeuJ ev a \/YfAM ev a.
Lemma YfAO ev a:YfAN ev a ->exists i,List.In i[8;16;232;24;32;40] /\ a=(ev+n2w i)%w.
Proof. intros[(i&I& ->)|(i&I& ->)];exists i;split;auto;cbn in*;tauto. Qed.
Lemma YfAP {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->YfAN ev a ->(off=192 \/off=200) ->Qad7.word_locals s ->word_value e=true ->evaluate(Store(YfP(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(YfAO _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YMV _ e s t None(ev+n2w off)%w 8(YdQ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd9k s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ymy;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem YfAQ {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yl en ev 112=panSem.Word msg ->Yer ev ->YH ev ->w2n msg+176<=scratchStart ->YfAN ev a -> (forall p s,reached Ya4 en p s ->Qad7.word_locals s) ->YdyV en a ->evaluate(Ya4,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(YfAO _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@YnW F a(memory en a)).
assert(Plan:Yez Ya4 en P Ya4).
{ refine(YAr Ya4 en P(YyH a(memory en a))Y21 YbRE _ _ Ya4 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y21 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YyH _ _ s z);[|exact Prior].
exact(YdJ no_reads Yh3 p Pure s z outcome(proj1 Ms)Eval).
+apply YbRD in Stores;unfold P,YnW in*.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)Ya4 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YNe _ _ _ _ _ Eval Flow)as ->.
*rewrite(YfAP s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(YfAP s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YbpQ en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Yfl s ev 72 w Current Slot Read)as Value.
destruct(YbT s z _ _ _ _(Ybj s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YxH in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,YnW in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YyH _ _ s z);[|exact Prior].
exact(YdJ _ Yh3(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
Lemma YfAR {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->Qad7.word_locals s ->Qad7.word_locals t.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E W;[injection E as<-;exact W|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;exact(IH _ _ E W).
Qed.
End Q2A.
Module QbBB.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qag Qcu QbI QcI QbK Qaq QaV QiB Qac Qdx Qbf Qdb Qap Qch Qav.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Import QFM QyU QY QO4 QUu Qah Qaw.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaEs.
Lemma YfAS {F}(en s t:state 64 F)ev msg addr a e r:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr -> (forall i,List.In i[48;56;80] ->addr<>(ev+n2w i)%w) ->reached YaN en(Store a e)s ->YbRx a e=true ->evaluate(Store a e,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M)as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold YbRx in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+apply(YbRo en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Frame v Val)as(w& ->).
destruct(YbRt a e Frame)as(i&Inside& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(YfP(strlit "ev")i)=Some(ValWord dst))in Dest;rewrite(YdQ s _ ev i(eq_trans G Ev))in Dest;injection Dest as<-;split;[|exact Logic.I].
exact(Away i Inside). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as<- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as<- <-;[|reflexivity].
exact(YEB _ _ _ _ _ _(Sep dst v A Val)Put).
Qed.
Theorem YfAT input ctxt s0 k en ev msg addr r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->(forall i,List.In i[48;56;80;64;72;184;192] ->addr<>(ev+n2w i)%w) -> (forall p args,YJ p(strlit "compute_jumpdests")args ->YcR YaN en(YnW addr(memory en addr))p(strlit "compute_jumpdests")args) -> (forall p f args,List.In f YbfR ->YJ p f args ->YcR YaN en(YnW addr(memory en addr))p f args) ->evaluate(YaN,en)=(r,t) ->Yah r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@YnW F addr(memory en addr))end.
assert(Keep:Yez YaN en P YaN).
{ refine(YAr _ _ P(YyH addr(memory en addr))YbqM YbqO _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold YbqM in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s z o(YN _ _ C _ _ Visit)E)Val).
+apply YbfO in Copy;subst p.
refine(YbNH YaN en P(YyH addr(memory en addr))None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(YbfL start u b ls rt addr M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Root At)Enter Floor)as Foot.
pose proof(YN _ _ C _ _ At)as Cu;unfold P,YnW in*;rewrite(Yh0 b(set_locals ls(dec_clock u))addr Cu Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)rr v Body);exact Prior.
+destruct p;try discriminate Direct;unfold P,YnW in*;rewrite(YfAS en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor(fun i H=>Away i(in_or_app[48;56;80] [64;72;184;192]i(or_introl H)))Visit Direct E);exact Val.
- intros p f args H Here;unfold YbqO in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(YeI Y4U YbRw dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:YfJ b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(YaR Y4U YbRw dispatch_readers_closed _(set_locals ls(dec_clock s))_ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,YnW in*;rewrite(Yh0 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+intros s b ls rt o z At Prior Enter E _;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i H;apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror H)). }
pose proof(YUW s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,YnW in*;rewrite(Yh0 b(set_locals ls(dec_clock s))addr Cu Foot(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)o z E);exact Prior.
+apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+unfold YbqN in Query;apply existsb_exists in Query as(g&In&Eq);apply bool_decide_spec in Eq;subst g;exact(Data p f args In Here). }
apply(Keep _ r _(reached_root _ _)eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow||contradiction.
Qed.
End QbBB.
Module Q6p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdg QJ QT QQ QZ QyN Qch QHK.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QCX Qbd.
Definition YfAU(p:prog 64):=match p with|Dec a _ _(Dec b _ _(Dec c _ _(DecCall d _ _ _ _)))=>bool_decide(a=strlit "msg") &&bool_decide(b=strlit "te") &&bool_decide(c=strlit "benv") &&bool_decide(d=strlit "written") |_=>false end.
Definition YfAV f:=negb(bool_decide(f=strlit "set_delegation")).
Example delegation_body_cut:forallb(cut_entry Yd2K YfAU YfAV)(functions guestAst)=true/\ YfA Yd2K YfAU YfAV Ya4=true/\ YfA Yd2K YfAU YfAV YcL=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfAW {F}(en entry:state 64 F)ev msg:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->reached Ya4 en YcL entry ->exists te count,Yl en msg 8=panSem.Word te/\Yl en te 152=panSem.Word count/\count<>n2w 0.
Proof.
intros M E Cells Message At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init End At)as(q&x&Call&Site&_).
destruct(Yl en msg 8)as[te]eqn:T;destruct(Yl en te 152)as[count]eqn:N.
exists te,count;split;[reflexivity|split;[exact N|]].
intros ->;assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yd2Q en x ev msg te q(proj1 M)E Dom Message T N Site);congruence.
Qed.
End Q6p.
Module Q1e.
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
Import QAw.
Open Scope N_scope.
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcu QcI Qaq QiB Qac Qdx Qap Qdg Qch.
Import asm.
Import panLang.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import Qv7 QHK QR4 QSm QyN.
Import Q0u Q6p.
Definition YfAX {F}(en:state 64 F)msg addr:=forall te count,Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya4 en YcL entry ->forall site s f args b ls rt,reached YcL entry site s ->YJ site f args ->Ybq6 f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Theorem YfAY input ctxt s0 k en ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ya4 en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->scratchStart<=w2n addr -> (forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YfAX en msg addr ->forall site s args b ls rt,reached Ya4 en site s ->YJ site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Ev Cells Msg Floor Away Data site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof(YN _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached Ya4 en YcL entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfAW en entry ev msg Me Ev Cells Msg Body)as(te&count&Te&N&Pos).
pose proof(reached_trans _ _ _ _ _ _ Root Body)as Hit.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
apply(Ybpv input ctxt s0 k entry ev addr D Hit(eq_trans G Ev)Floor Away).
intros p u f xs q loc sh V Call Sel H;destruct(Ybq7 f Sel)as[Id|[Id|Other]];[subst f|subst f|exact(Data te count Te N Pos entry Body p u f xs q loc sh V Call Other H)].
- exact(Ybq3 start u p xs q loc sh addr M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Hit V)Call H Floor).
- exact(Ybq5 input ctxt s0 k entry p u xs q loc sh addr D Hit V Call H Floor).
Qed.
End Q1e.
Module QcX.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import QG QJ Qig Qaq QaNE Q1W Qdt.
Definition YfAZ {F}(start:state 64 F):Prop:=forall en site s xs b ls rt,reached QG.entry_call start YaN en ->reached YaN en site s ->YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->forall field h tab key,YF7(set_locals ls(dec_clock s))field h tab key ->YcQN(set_locals ls(dec_clock s))tab \/Yd63(set_locals ls(dec_clock s))tab.
End QcX.
Module QbBC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qc0 Qang Qaf QJ QaS Qanh QY QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import Qav Qdc Qce Qqp QbH Qe3 Qfd Qaq.
Local Example log_floor_checks:check_marks[]log_body=true/\Yg8 log_body=true/\ excludes_site Ynb Yno log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfAa {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached log_body en p s ->Ydqu p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct log_floor_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached log_body en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Yom log_body en floor Code NoReset Ydqu(proj2(proj2(proj2 ProofBatch0065.Qanh.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma YfAb {F}(en entry caller:state 64 F)root p floor span key target:code en=Yi ->YaJ floor(globals en) ->reached log_body en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YQR caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YN _ _ Code _ _ From)as EntryCode.
refine(Ydqt root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(YfAa en state floor _ Code Alloc(reached_trans _ _ _ _ _ _ From(Y8 _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Definition YfAc(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;panLang.Const off])_=>bool_decide(k=strlit "log") && (w2n off<=?32) |_=>false end.
Definition YfAd(p:prog 64):=match p with|panLang.Call _ f[Var Local k;_;panLang.Const n]=>bool_decide(f=strlit "memcpy") &&bool_decide(k=strlit "log_address") &&(w2n n=?20) |_=>false end.
Theorem YfAe {F}(en caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->lreach log_body en p caller ->YfAc p=true ->YQR caller(strlit "log")40 floor.
Proof. intros C A At Hit;exact(YfAb en en caller _ p floor 40(strlit "log")YfAc C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Theorem YfAf {F}(en caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->lreach log_body en p caller ->YfAd p=true ->YQR caller(strlit "log_address")24 floor.
Proof. intros C A At Hit;exact(YfAb en en caller _ p floor 24(strlit "log_address")YfAd C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit). Qed.
Import QU Qaa.
Import Parameters.
Theorem YfAg {F}(en caller:state 64 F)floor off value dst:code en=Yi ->YaJ floor(globals en) ->lreach log_body en(Store(increment(strlit "log")off)value)caller ->w2n off<=32 ->eval caller(increment(strlit "log")off)=Some(ValWord dst) ->floor<=w2n dst/\w2n dst+8<=scratchStart.
Proof.
intros C A At Small Address.
assert(Test:YfAc(Store(increment(strlit "log")off)value)=true).
{ change((true&& (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Small. }
destruct(YfAe en caller floor _ C A At Test)as(base&Ptr&Low&High).
rewrite(Ybj caller _ base off Ptr)in Address;injection Address as<-.
replace(w2n(base+off)%w)with(w2n base+w2n off);[change(w2n Qad.Yy)with scratchStart in High;lia|].
symmetry;rewrite<-(n2w_w2n off)at 1;rewrite Yq by(change(w2n Qad.Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Import extra.
Theorem YfAh {F}(en caller:state 64 F)floor src dst from len:code en=Yi ->YaJ floor(globals en) ->lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "log_address");src;panLang.Const(n2w 20)])caller ->extra.OPT_MMAP(eval caller)[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]=Some[ValWord dst;ValWord from;ValWord len] ->floor<=w2n dst/\w2n dst+w2n len<=scratchStart.
Proof.
intros C A At Args;destruct(YfAf en caller floor _ C A At eq_refl)as(base&Ptr&Low&High).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Ptr;rewrite Ptr in Args;destruct(eval caller src);[|discriminate];injection Args as<- _<-.
change(w2n(n2w 20:word 64))with 20;change(w2n Qad.Yy)with scratchStart in High;lia.
Qed.
End QbBC.
Module QbBD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qc0 Qang Qaf QJ QaS Qanh QY QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YNM:=(Yh guestFn_emit_transfer_log).
Import Qav Qdc Qce Qqp QbH Qe3 Qfd Qaq.
Local Example emitter_floor_checks:check_marks[]YNM=true/\Yg8 YNM=true/\ excludes_site Ynb Yno YNM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfAi {F}(en s:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->reached YNM en p s ->Ydqu p=true ->YaJ floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct emitter_floor_checks as(Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached YNM en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(Yom YNM en floor Code NoReset Ydqu(proj2(proj2(proj2 ProofBatch0065.Qanh.replay_heap_observers_checked)))Marks Pure Alloc p s Site Observer).
Qed.
Local Lemma YfAj {F}(en entry caller:state 64 F)root p floor span key target:code en=Yi ->YaJ floor(globals en) ->reached YNM en root entry ->keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->lreach root entry p caller ->target p=true ->YQR caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(YN _ _ Code _ _ From)as EntryCode.
refine(Ydqt root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name&_);apply bool_decide_spec in Name;subst m0.
refine(YfAi en state floor _ Code Alloc(reached_trans _ _ _ _ _ _ From(Y8 _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.
Import QbBC.
Definition YfAk(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "memzero") |_=>false end.
Definition YfAl(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be32") |_=>false end.
Theorem YfAm {F}(en caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->lreach YNM en p caller -> (YfAc p=true ->YQR caller(strlit "log")40 floor) /\ (YfAk p=true ->YQR caller(strlit "topics")96 floor) /\ (YfAl p=true ->YQR caller(strlit "data")32 floor).
Proof.
intros C A At;repeat split;intros Hit.
- exact(YfAj en en caller _ p floor 40(strlit "log")YfAc C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(YfAj en en caller _ p floor 96(strlit "topics")YfAk C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
- exact(YfAj en en caller _ p floor 32(strlit "data")YfAl C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)At Hit).
Qed.
Definition YfAn(k:varname)(p:prog 64):=match p with|Store _(Var Local name)=>bool_decide(name=k)|_=>false end.
Lemma YfAo {F}(en caller:state 64 F)floor p:code en=Yi ->YaJ floor(globals en) ->lreach YNM en p caller -> (YfAn(strlit "topics")p=true ->YQR caller(strlit "topics")96 floor) /\ (YfAn(strlit "data")p=true ->YQR caller(strlit "data")32 floor).
Proof.
intros C A At;split;intros Hit.
- exact(YfAj en en caller _ p floor 96(strlit "topics") (YfAn(strlit "topics"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "topics")96(YfAn(strlit "topics"))false YNM=true);vm_compute;reflexivity)At Hit).
- exact(YfAj en en caller _ p floor 32(strlit "data") (YfAn(strlit "data"))C A(reached_root _ _)ltac:(vm_compute;reflexivity)ltac:(change(retains_allocated_buffer(strlit "data")32(YfAn(strlit "data"))false YNM=true);vm_compute;reflexivity)At Hit).
Qed.
End QbBD.
Module QbBE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YNM:=(Yh guestFn_emit_transfer_log).
Import Qdc QbBD QbBC QK1 QaW Qbe Qr7 Qaa QU Qad.
Import finite_map.
Import lemmas.
Import QZa QaK QbP Qdx Qbo.
Local Definition put off value:prog 64:=Store(increment(strlit "log")(n2w off))value.
Local Example record_stores:collect_sites YfAc YNM= [put 0(Var Global(strlit "vm_system_address"));put 8(Var Local(strlit "topics"));put 16(Const(n2w 3));put 24(Var Local(strlit "data"));put 32(Const(n2w 32))].
Proof. reflexivity. Qed.
Theorem YfAp {F}(en x t:state 64 F)floor q r a:code en=Yi ->YiN en(strlit "vm_system_address") ->YaJ floor(globals en) ->lreach YNM en q x ->YfAc q=true ->evaluate(q,x)=(r,t) ->YaX r ->w2n a+8<=floor ->memory t a=memory x a.
Proof.
intros C Sys Floor Site Mark Run Flow Low.
destruct(proj1(YfAm en x floor q C Floor Site)Mark)as(base&Log&Bound&High).
assert(Put:forall off val w,off<=32 ->eval x val=Some(ValWord w) ->q=put off val ->memory t a=memory x a).
{ intros off val w Lim Value ->;unfold put in Run.
pose proof(YNe _ _ _ _ _ Run Flow)as Normal;subst r.
apply(proj2(proj2(YbT x t _ _ _ w(Ybj _ _ base(n2w off)Log)Value Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(change(w2n Yy)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YfAo en x floor q C Floor Site)as(Topics&Data).
destruct(Yse _ _ _ _ _(Y8 _ _ _ _ Site)Sys)as(address&Addr).
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite record_stores in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Put 0(Var Global(strlit "vm_system_address"))address ltac:(lia)Addr eq_refl).
- destruct(Topics eq_refl)as(w&V&_);exact(Put 8(Var Local(strlit "topics"))w ltac:(lia)V eq_refl).
- exact(Put 16(Const(n2w 3)) (n2w 3)ltac:(lia)eq_refl eq_refl).
- destruct(Data eq_refl)as(w&V&_);exact(Put 24(Var Local(strlit "data"))w ltac:(lia)V eq_refl).
- exact(Put 32(Const(n2w 32)) (n2w 32)ltac:(lia)eq_refl eq_refl).
Qed.
End QbBE.
Module QbBF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YNM:=(Yh guestFn_emit_transfer_log).
Import Qdc Qaq QbBD QK1 QaW Qr8 Qbe QadA Qr7 QbI Qaa QU Qad.
Import finite_map.
Import lemmas.
Local Definition YfAq(off:N):exp 64:=if off=?0 then Var Local(strlit "topics")else increment(strlit "topics")(n2w off).
Local Definition copy_at off src len:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[YfAq off;src;Const(n2w len)].
Local Definition zero_at off len:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[YfAq off;Const(n2w len)].
Local Example topic_calls:collect_sites YfAk YNM=[copy_at 0(Var Global(strlit "transfer_topic"))32;zero_at 32 12;copy_at 44(Var Local(strlit "sender"))20;zero_at 64 12;copy_at 76(Var Local(strlit "recipient"))20].
Proof. reflexivity. Qed.
Local Lemma YfAr {F}(s:state 64 F)base off:Ya s(strlit "topics")base ->eval s(YfAq off)=Some(ValWord(base+n2w off)%w).
Proof. intros Ptr;unfold YfAq;destruct(N.eqb_spec off 0)as[->|Diff];[rewrite(proj1 WORD_ADD_0);exact Ptr|exact(Ybj _ _ _ _ Ptr)]. Qed.
Local Example topic_decls:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)) /\ FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YfAs {F}(x z:state 64 F)src off size body ls rt v a base:code x=Yi ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yy ->off+size<=96 ->entry_call x(strlit "memcpy")[YfAq off;src;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(dst& -> &Addr&D).
destruct(YdG x _ _ _ _ _ _ _ _ 2%nat _ _ C Enter(proj1 topic_decls)eq_refl eq_refl)as(n&_&Len&Nw).
rewrite(YfAr x base off Ptr)in Addr;injection Addr as<-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as<-.
change(w2n Yy)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(YYC _ z _ size v D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run);left;lia.
Qed.
Local Lemma YfAt {F}(x z:state 64 F)off size body ls rt v a base:code x=Yi ->Ya x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n Yy ->off+size<=96 ->entry_call x(strlit "memzero")[YfAq off;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(dst& -> &Addr&D).
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter(proj2 topic_decls)eq_refl eq_refl)as(n&_&Len&Nw).
rewrite(YfAr x base off Ptr)in Addr;injection Addr as<-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as<-.
change(w2n Yy)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(en:=set_locals ls(dec_clock x))in*.
assert(Below:w2n a+8<=w2n(base+n2w off)%w)by lia.
pose proof(YdAh en(base+n2w off)%w size a D Nw ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia) (or_introl Below))as Sep.
exact(Yh0(Yh guestFn_memzero)en a C Sep(_,en)(reached_root _ _)eq_refl _ _ Run).
Qed.
Theorem YfAu {F}(en x z:state 64 F)floor q f args body ls rt v a:code en=Yi ->YaJ floor(globals en) ->lreach YNM en q x ->YfAk q=true ->YJ q f args ->entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->w2n a+8<=floor ->memory z a=memory x a.
Proof.
intros C Floor Site Mark Here Enter Run Low.
destruct(proj1(proj2(YfAm en x floor q C Floor Site))Mark)as(base&Ptr&Bound&High).
pose proof(Ydb _ _ _ _ C Site)as Cx.
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite topic_calls in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]];destruct Here as[Fname Arg];subst f args.
all:first[refine(YfAs x z _ _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia|refine(YfAt x z _ _ body ls rt v a base Cx Ptr ltac:(lia)High _ Enter Run);lia].
Qed.
End QbBF.
Module QbBG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qbq Qc6 QaS Qfs Qad QjR Qae QQ QJ.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import ProtectedGlobal Qa4 QcG Qby Qil.
Import Parameters.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation append:=(Yh guestFn_log_append).
Local Definition helpers:=map strlit["memcpy";"memzero";"bswap64";"st_be32";"st_be64";"u256_to_be32";"u256_is_zero";"lst_push";"log_append"].
Local Definition table:=fold_left YrI helpers YPq.
Local Definition YfAv:=map strlit["bs";"ts";"bal_accounts";"bal_idx_accts"].
Local Example log_effects:forallb(fun p=>arena_check table p&&forallb(fun k=>call_global_check k(preserves_key k 8)p)YfAv)[emitter;append]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfAw {F}(s t:state 64 F)b hp ret:List.In b[emitter;append] ->mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(b,s)=(Some(panSem.Return ret),t) -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->exists top,table_heap_frame s t hp top/\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts").
Proof.
intros In M Ptr Al Limit E Words;pose proof log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena&Keys).
assert(Frontier:@Yb6z(YaJ(w2n hp))F b).
{ refine(Yqo _(Yts(w2n hp))_ _ _ Arena).
exact(Yp4 YrI(@YtF(YaJ(w2n hp))F) (@YE3(YaJ(w2n hp))(Yts(w2n hp))F)helpers YPq(YbJn(w2n hp))). }
assert(Alignment:@Yb6z YDl F b).
{ refine(Yqo _ Ybl1 _ _ _ Arena).
exact(Yp4 YrI(@YtF YDl F) (@YE3 YDl Ybl1 F)helpers YPq Ybl2). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top&End&Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w&W&Alw);rewrite End in W;injection W as<-.
assert(Names:forall k,List.In k YfAv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(YbU k _(YbM k 8)_(proj1(forallb_forall _ _)Keys k K)s t _(proj1 M)E). }
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exists top;split;[constructor|split];try assumption;apply Names;cbn;tauto.
Qed.
Import Qap.
Import lemmas.
End QbBG.
Module QbBH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YNM:=(Yh guestFn_emit_transfer_log).
Import Qdc Qaq QbBD QbBC QK1 QaW Qr8 Qbe Qr7 Qaa QU Qse Qad.
Import finite_map.
Import lemmas.
Import QbP Qdx QbBE QbBF QbBG QaEj QcG Qby Qae QpI Qfz Qf2 QdF QZ Qil QvO QfV Qaj Qab QQ.
Import Parameters.
Local Abbreviation append:=(Yh guestFn_log_append).
Local Definition names:=map strlit["u256_is_zero";"alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition allows f:=existsb(fun k=>bool_decide(k=f))names.
Local Definition leaf q:=Yqe q||YfAc q.
Local Example log_checked:Yfm leaf allows YNM=true/\forallb YeU names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example YbAK:collect_sites YfAl YNM=[Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "amount");Var Local(strlit "data")]].
Proof. reflexivity. Qed.
Definition YfAx {F}(en:state 64 F):=forall q x args b ls rt,lreach YNM en q x ->YJ q(strlit "log_append")args ->entry_call x(strlit "log_append")args b ls rt ->let call:=set_locals ls(dec_clock x)in exists ev log l data,b=append/\Ya call(strlit "e")ev/\Ya call(strlit "log")log/\ Yl call ev 88=Word l/\Yl call l 0=Word data/\Yl call l 8=Word(n2w 0) /\Yl call l 16=Word(n2w 4) /\ scratchStart<=w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev.
Theorem YfAy {F}(en t:state 64 F)hp ret:mapped en ->YiN en(strlit "vm_system_address") ->Yn en hp ->w2n hp<=w2n Yy ->YfAx en ->evaluate(YNM,en)=(Some(panSem.Return ret),t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros M Sys H Max Layout Run a Low.
assert(Floor:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 F=>memory x a=memory en a).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y).
{ intros x y D Prev;unfold P in*;now rewrite(f_equal fst D:memory y=memory x). }
refine(Yeu5 YNM en P Same leaf allows _ _ YNM(proj1 log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+exact(ProofBatch0063.Qfz.Ydgi YNM en P Same(proj1 M)q Pure).
+intros x r y At Prior Ex Flow;unfold P in*;rewrite(YfAp en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(k&K&Eq);apply bool_decide_spec in Eq;subst k.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
destruct(YcD x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 log_checked)f K)Enter Ex Flow)as(value& ->).
unfold P in*;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct Enter as(vs&_&L&_);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@Yt3 F 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+destruct Enter as(vs&_&L&_);rewrite C in L;exact(f_equal(fun m=>m a)(Ybnw vs b ls rt(dec_clock x)y value L C Ex)).
+refine(YfAu en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
+refine(YfAu en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
+assert(Mark:YfAl q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(proj2(proj2(YfAm en x(w2n hp)q(proj1 M)Floor At))Mark)as(data&D&B&High).
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite YbAK in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter encode_decl eq_refl eq_refl)as(out& -> &Ep&Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as<-.
apply(proj2(YdNy(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yy);lia)Ex));left;lia.
+destruct(Layout q x args b ls rt At Here Enter)as(ev&log&l&data& -> &Ev&Lg&L&D&N&Cap&Above&Gap&Span).
apply(YcNi(set_locals ls(dec_clock x))y ev log l data(n2w 0)(n2w 4)value C Ev Lg L D N Cap ltac:(vm_compute;reflexivity)Ex a).
*intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);change(w2n Yy)with scratchStart in Max;lia.
*rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst a;change(w2n Yy)with scratchStart in Max;lia.
Qed.
Import QcG.
Theorem YfAz {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in mapped en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YiN en(strlit "vm_system_address") ->YfAx en ->evaluate(YNM,en)=(Some(panSem.Return ret),t) ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg M Init Owned Room Before Sys Layout Run.
pose proof(proj1 Init)as(h&os&fs&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(YfAy en t h ret M Sys Ptr Max Layout Run)as Words.
destruct(YfAw en t YNM h ret(or_introl eq_refl)M Ptr Al Max Run Words)as(top&Frame&Names&Ix).
split;[exact(YhJ en t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M Init Owned Room Frame Names Ix)|].
intros a A;apply Words;pose proof(Before a A);pose proof(Fits _ _ Owned);lia.
Qed.
End QbBH.
Module QbBI.
Import Base.
Import words.
Import mlstring.
Import panLang.
Import panSem.
Import QaM QJ SiteTracker QT.
Open Scope N_scope.
Section LinearPrefix.
Variables(mark atom:prog 64->bool) (binding:funname->bool).
Fixpoint lexical_spine_frame_check(p:prog 64):bool:=if mark p then true else match p with|Seq a b=>atom a&&lexical_spine_frame_check b|Dec _ _ _ b=>lexical_spine_frame_check b|DecCall _ _ f _ b=>binding f&&lexical_spine_frame_check b|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(cell:word 64).
Hypothesis atoms:forall p s t,lreach root start p s ->atom p=true ->evaluate(p,s)=(None,t) ->memory t cell=memory s cell.
Hypothesis calls:forall k sh f args tail s b ls rt value mid,lreach root start(DecCall k sh f args tail)s ->binding f=true ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->memory mid cell=memory s cell.
Theorem YfB0 p(s finish:state 64 F)target:lexical_spine_frame_check p=true ->lreach root start p s ->caller_path mark target finish p s ->memory finish cell=memory s cell.
Proof.
intros Check Visit Path;induction Path as[ |key sh e body st val Unmarked Eval Shape Tail IH|left right st mid Unmarked Eval Tail IH|key sh f args body st pc ls rt val mid Unmarked Entry Eval Shape Ret Tail IH].
- reflexivity.
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
assert(At:lreach root start body(set_var key val st)).
{ exact(lrs _ _ _ _ _ _ Visit(l_dec _ _ _ _ _ _ Eval Shape)). }
exact(IH Check At).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Left&Right).
pose proof(atoms left st mid(lrs _ _ _ _ _ _ Visit(l_seql _ _ _))Left Eval)as Before.
exact(eq_trans(IH Right(lrs _ _ _ _ _ _ Visit(l_seqr _ _ _ _ Eval)))Before).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Call&Rest).
pose proof(calls key sh f args body st pc ls rt val mid Visit Call Entry Eval)as Before.
exact(eq_trans(IH Rest(lrs _ _ _ _ _ _ Visit(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Eval Shape Ret)))Before).
Qed.
End LinearPrefix.
End QbBI.
Module QbBJ.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QajO Qfv Qbj Qaaz Qa2a QfR QaA QfV Qak Qab QJ Qaq Qaf QN QT QU QG Qc0.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition YfB1:=Yh guestFn_move_ether.
Local Definition YfB2 key:list(exp 64):= [panLang.Load YhN(Op asm.Add[Var Local key;Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition YfB3 key addr tail:prog 64:=DecCall key One(strlit "get_account")[Var Local addr]tail.
Local Definition YfB4 key addr:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local addr;Var Local key].
Local Definition YfB5:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YfB6:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")(YfB2(strlit "r")).
Local Definition YfB7:prog 64:=YfB3(strlit "r")(strlit "recipient") (Seq(Y7f(strlit "r"))(Seq YfB6(Seq(YdbT(strlit "r"))(Seq(YfB4(strlit "r")(strlit "recipient"))YfB5)))).
Local Definition YfB8:prog 64:=DecCall(strlit "nb")YhN(strlit "u256_sub")(YfB2(strlit "s")) (Seq(YdbT(strlit "s"))(Seq(YfB4(strlit "s")(strlit "sender"))YfB7)).
Local Definition YfB9:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0))) (Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition YfBA:prog 64:=DecCall(strlit "lt")One(strlit "u256_lt")(YfB2(strlit "s")) (Seq YfB9(Seq(Y7f(strlit "s"))YfB8)).
Local Example move_ether_shape:YfB1=YfB3(strlit "s")(strlit "sender")YfBA.
Proof. reflexivity. Qed.
Local Example get_account_decl:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example commit_decl:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example add_decl:FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_u256_add,YhN)).
Proof. vm_compute;reflexivity. Qed.
Local Example move_decl:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",YhN)],(YfB1,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YfB1.
Definition YfBB {F} root(start:state 64 F)a:Prop:=forall body s t value, (body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->reached root start body s ->evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Local Lemma YfBC {F} root(start s t:state 64 F)key addr tail ret a:code s=Yi ->YfBB root start a ->reached root start(YfB3 key addr tail)s ->evaluate(YfB3 key addr tail,s)=(Some(panSem.Return ret),t) ->exists en last:state 64 F,reached root start tail en/\ evaluate(tail,en)=(Some(panSem.Return ret),last) /\memory en a=memory s a/\ memory t a=memory last a.
Proof.
intros Code Summary At Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof(Yal s _ _ _ _ _ _ _ _ Code get_account_decl Lookup)as ->.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,last end.
split;[exact Post|split;[exact Tail|split;[|exact(f_equal(fun x=>memory x a)Frame)]]].
exact(Summary _ _ mid value(or_introl eq_refl)Read Get).
Qed.
Local Lemma YfBD {F} root(start s t:state 64 F)key addr a:code s=Yi ->YfBB root start a ->reached root start(YfB4 key addr)s ->evaluate(YfB4 key addr,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Summary At Run.
destruct(Ydh s t None(strlit "modify_state_commit")[Var Local addr;Var Local key]Run)as(body&ls&rt&value&out&Enter&Body&Frame&_).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _ Code commit_decl Lookup)as ->.
assert(Visit:reached root start(Yh guestFn_modify_state_commit) (set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter)). }
change(memory(Yj t)a=memory s a);rewrite Frame.
exact(Summary _ _ out value(or_intror eq_refl)Visit Body).
Qed.
Local Lemma YfBE {F} root(start s t:state 64 F)p q ret:no_return p=true ->reached root start(Seq p q)s ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(panSem.Return ret),t) /\ reached root start p s/\reached root start q mid.
Proof.
intros No At Run.
destruct(YdO _ _ _ _ _(fun s t value E=>no_return_sound(p,s)No _ _ E value eq_refl)Run)as(mid&First&Rest).
exists mid;split;[exact First|split;[exact Rest|split]].
- exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)).
Qed.
Local Lemma YfBF {F}(s t:state 64 F):evaluate(YfB9,s)=(None,t) ->memory t=memory s.
Proof.
unfold YfB9;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body].
- repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
- intros[= <-];reflexivity.
Qed.
Local Lemma YfBG input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start root scope ->YfBB root scope a ->scratchStart<=w2n a ->reached root scope YfB7 s ->evaluate(YfB7,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run.
pose proof(YN QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(YfBC root scope s t _ _ _ ret a(YN root scope ScopeCode _ _ At)Summary At Run)as(en&final&En&Tail&Before&Exit).
destruct(YfBE _ _ _ _(Y7f(strlit "r"))_ ret eq_refl En Tail)as(mid&Copy&Next&AtCopy&AtNext).
destruct(YdbV input ctxt initial k(strlit "r")en mid a D(reached_trans _ _ _ _ _ _ Root AtCopy) (YN root scope ScopeCode _ _ AtCopy)Above Copy)as(base&Bound&Fit&Copied).
destruct(YfBE _ _ _ _ YfB6 _ ret eq_refl AtNext Next)as(sum&Add&StoreTail&AtAdd&AtStore).
pose proof(YN root scope ScopeCode _ _ AtAdd)as Cm.
destruct(Ydh mid sum(Some(strlit "nb"))(strlit "u256_add")(YfB2(strlit "r"))Add)as(body&ls&rt&value&out& (vs&Args&Lookup&Clock) &Pure&Frame&Bind).
rewrite Cm in Lookup.
pose proof(@Yt3 _ 8(strlit "u256_add")eq_refl vs body ls rt Lookup(set_locals ls(dec_clock mid))out _ Cm Pure)as Same.
assert(SumMemory:memory sum=memory mid).
{ change(memory(Yj sum)=memory mid);rewrite Frame;exact(f_equal fst Same). }
assert(Ptr:Ya sum(strlit "r")base).
{ unfold Ya in*;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Bound. }
destruct(YaUD mid sum(strlit "nb")(strlit "u256_add")(YfB2(strlit "r"))_ _ _ ltac:(rewrite Cm;exact add_decl)Add)as(word&Value&Shape).
destruct(YfBE _ _ _ _(YdbT(strlit "r"))_ ret eq_refl AtStore StoreTail)as(updated&Write&CommitTail&_&CommitAt).
pose proof(YdbU sum updated(strlit "r")base word a Ptr Value Shape Fit Above Write)as Record.
destruct(YfBE _ _ _ _(YfB4(strlit "r")(strlit "recipient"))_ ret eq_refl CommitAt CommitTail)as(committed&Commit&Return&Reached&_).
pose proof(YfBD root scope updated committed(strlit "r")(strlit "recipient")a(YN root scope ScopeCode _ _ Reached)Summary Reached Commit)as Cmtd.
change(evaluate(panLang.Return(Const(n2w 0)),committed)=(Some(panSem.Return ret),final))in Return.
apply Yqg in Return;subst final.
rewrite Exit;change(memory committed a=memory s a).
rewrite Cmtd,Record,SumMemory,Copied,Before;reflexivity.
Qed.
Theorem YfBH input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start root scope ->YfBB root scope a ->scratchStart<=w2n a ->reached root scope YfB1 s ->evaluate(YfB1,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run;rewrite move_ether_shape in At,Run.
pose proof(YN QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(YfBC root scope s t _ _ _ ret a(YN root scope ScopeCode _ _ At)Summary At Run)as(en&final&En&Tail&Before&Exit).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ En Tail)as(vs&body&ls&rt&flag&out&last&A&L&_&Pure&AtTest&TestTail&Last&_).
pose proof(YN root scope ScopeCode _ _ En)as Ce.
rewrite Ce in L.
pose proof(@Yt3 _ 8(strlit "u256_lt")eq_refl vs body ls rt L(set_locals ls(dec_clock en))out _ Ce Pure)as TestMem.
lazymatch type of TestTail with evaluate(_,?state)=_=>set(tested:=state)in*end.
destruct(YfBE _ _ _ _ YfB9 _ ret eq_refl AtTest TestTail)as(passed&Test&Continue&_&Passed).
destruct(YfBE _ _ _ _(Y7f(strlit "s"))_ ret eq_refl Passed Continue)as(copied&Copy&Sub&AtCopy&AtSub).
destruct(YdbV input ctxt initial k(strlit "s")passed copied a D(reached_trans _ _ _ _ _ _ Root AtCopy) (YN root scope ScopeCode _ _ AtCopy)Above Copy)as(base&Bound&Fit&CopyMem).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtSub Sub)as(vs1&b1&ls1&rt1&word&result&post&A1&L1&_&Pure1&AtStore&StoreTail&End&_).
pose proof(YUQ(strlit "nb")YhN(strlit "u256_sub") (YfB2(strlit "s"))_ copied last ret vs1 b1 ls1 rt1 word result Sub A1 L1 Pure1)as Shape.
pose proof(YN root scope ScopeCode _ _ AtSub)as Cs.
rewrite Cs in L1.
pose proof(@Yt3 _ 8(strlit "u256_sub")eq_refl vs1 b1 ls1 rt1 L1(set_locals ls1(dec_clock copied))result _ Cs Pure1)as SubMem.
lazymatch type of StoreTail with evaluate(_,?state)=_=>set(bound:=state)in*end.
assert(Ptr:Ya bound(strlit "s")base).
{ unfold bound,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Value:FLOOKUP(locals bound)(strlit "nb")=Some word).
{ unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YfBE _ _ _ _(YdbT(strlit "s"))_ ret eq_refl AtStore StoreTail)as(updated&Write&CommitTail&_&CommitAt).
pose proof(YdbU bound updated(strlit "s")base word a Ptr Value Shape Fit Above Write)as StoreMem.
destruct(YfBE _ _ _ _(YfB4(strlit "s")(strlit "sender"))_ ret eq_refl CommitAt CommitTail)as(committed&Commit&Recip&Reached&R).
pose proof(YfBD root scope updated committed(strlit "s")(strlit "sender")a(YN root scope ScopeCode _ _ Reached)Summary Reached Commit)as CommitMem.
rewrite Exit;change(memory(Yj final)a=memory s a);rewrite Last.
change(memory(Yj last)a=memory s a);rewrite End.
change(memory post a=memory s a).
rewrite(YfBG input ctxt initial k root scope committed post ret a D Code Root Summary Above R Recip),CommitMem,StoreMem.
change(memory result a=memory s a).
pose proof(f_equal fst SubMem)as SubSame.
change(memory result=memory copied)in SubSame.
rewrite SubSame,CopyMem,(YfBF _ _ Test).
pose proof(f_equal fst TestMem)as TestSame.
change(memory out=memory en)in TestSame.
change(memory out a=memory s a);rewrite TestSame;exact Before.
Qed.
Import Qf2 QaV QY.
Local Example move_ether_quiet:YeU(strlit "move_ether")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfBI input ctxt initial k site caller args body ls rt a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt -> (reached QG.entry_call start YfB1(set_locals ls(dec_clock caller)) ->YfBB YfB1(set_locals ls(dec_clock caller))a) ->scratchStart<=w2n a ->forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->Yah outcome ->memory t a=memory caller a.
Proof.
intros D start Code Visit Called Entry Summary Above outcome t Run Flow.
pose proof(YN _ _ Code _ _ Visit)as CallerCode.
destruct outcome as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ subst tag;exfalso.
pose proof(YsZ caller(strlit "move_ether")args body ls rt CallerCode Entry move_ether_quiet)as Quiet.
exact(YjH(body,set_locals ls(dec_clock caller))CallerCode Quiet _ _ Run payload eq_refl). }
pose proof Entry as(vs&Args&Lookup&Tick).
pose proof(Yal caller _ _ _ _ _ _ _ _ CallerCode move_decl Lookup)as ->.
assert(Edge:child_run site caller YfB1(set_locals ls(dec_clock caller))).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit Edge)as Actual.
exact(YfBH input ctxt initial k YfB1(set_locals ls(dec_clock caller))(set_locals ls(dec_clock caller))t ret a D Code Actual(Summary Actual)Above(reached_root _ _)Run).
Qed.
End QbBJ.
Module QjF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAP QdI QbBJ QiK Qil Qap Qaci QZJ Qbf QaV QJ Qaq Qaf QY QG QN QT Qav Qeh.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfBJ(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Definition YfBK:=let fs:=call_closure 5000[](Qeh.callees prologue)in fun f=>existsb(fun g=>bool_decide(g=f))fs.
Local Definition YfBL f:=prologue_reads f||bool_decide(f=strlit "move_ether").
Local Example transfer_prefix_checked:forallb(YaD YfBJ YfBK)(functions guestAst)=true/\ reached_prefix_check YfBJ YfBK(arithmetic_read_only prologue_reads)YfBL prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfBM {F}(start en:state 64 F)a:Prop:=forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->reached QG.entry_call start(Yh guestFn_move_ether)(set_locals ls(dec_clock s)) ->YfBB(Yh guestFn_move_ether)(set_locals ls(dec_clock s))a.
Definition YxS {F}(en:state 64 F)a:=forall site caller args body ls rt,reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->Yah outcome ->memory t a=memory caller a.
Lemma YfBN input ctxt initial k en a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->scratchStart<=w2n a ->YfBM start en a ->YxS en a.
Proof.
intros D start Pro High Sites p s args b ls sh At Here Enter.
exact(YfBI input ctxt initial k p s args b ls sh a D(evaluate_decls_functions _ guestAst initial D)(reached_trans _ _ _ _ _ _ Pro At)Here Enter(Sites p s args b ls sh At Here Enter)High).
Qed.
Theorem YfBO input ctxt initial k en s site a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->YxS en a ->scratchStart<=w2n a ->reached prologue en site s ->YfBJ site=true ->memory s a=memory en a.
Proof.
intros D start Root Transfer Above Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YN _ _ C0 _ _ Root)as C.
pose proof(transfer_prefix_checked)as(Closed&Prefix).
refine(reached_prefix_sound YfBJ YfBK(arithmetic_read_only prologue_reads)YfBL prologue en(YnW a(memory en a))(YyH a(memory en a))_ _ Closed prologue Prefix en site s C(reached_root _ _)eq_refl Visit Here).
- intros p Pure u outcome t At Prior Run Flow.
apply(YyH _ _ u t);[|exact Prior].
exact(YdJ prologue_reads YbNM p Pure u t outcome(YN _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold YfBL in Summary;apply orb_true_iff in Summary as[Pure|Move].
+pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(YN _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(YyH _ _ u t);[|exact Prior].
exact(YbNM f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+apply bool_decide_spec in Move;subst f;unfold YnW in*.
rewrite(Transfer p u args body ls rt At Called Enter outcome t Run Flow).
exact Prior.
Qed.
Theorem YfBP input ctxt initial k en site s ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start prologue en ->YH ev ->Yhy en ev a -> (forall cell,w2n a<w2n cell ->YxS en cell) ->scratchStart<=w2n a ->reached prologue en site s ->YfBJ site=true ->Yhy s ev a.
Proof.
intros D start Root Record Logs Transfer Above Visit Here.
apply(YuF en s ev a Record Logs).
intros cell Later;assert(High:scratchStart<=w2n cell)by lia.
exact(YfBO input ctxt initial k en s site cell D Root(Transfer cell Later)High Visit Here).
Qed.
End QjF.
Module QbBK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qav QaW QcT Qbd Qeh QjF QdI Qaq QJ QN.
Open Scope N_scope.
Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition emitting f:=bool_decide(f=emit_name).
Local Definition emit_mark(p:prog 64):bool:=match p with|DecCall k One f[Var Local amount] (Seq(If _(panLang.Return _)Skip) (DecCall log One alloc[Const bytes]_)) =>bool_decide(k=strlit "z")&&bool_decide(f=strlit "u256_is_zero")&&bool_decide(amount=strlit "amount")&&bool_decide(log=strlit "log")&&bool_decide(alloc=strlit "alloc")&&bool_decide(bytes=n2w 40) |_=>false end.
Local Definition append_mark(p:prog 64):bool:=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append") |_=>false end.
Local Definition YfBQ(p:prog 64):bool:=match p with DecCall _ _ f _ _=>emitting f|_=>false end.
Local Definition YfBR:=Eval vm_compute in call_closure 5000[](Qeh.callees prologue).
Local Definition YfBS f:=existsb(fun n=>bool_decide(n=f))YfBR.
Local Example append_needs_emit:forallb(cut_entry emit_mark append_mark YfBS)(functions guestAst)=true/\ YfA emit_mark append_mark YfBS prologue=true/\ Ye1 emit_mark prologue=[emit_body].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example append_emit_incoming:forallb(Yrq emit_mark emitting)(functions guestAst)=true/\ forallb(YaD(Yiw emit_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw emit_mark(fun _=>false))(fun _=>true)prologue=true/\ emit_mark prologue=false/\ forallb(YaD YfBQ YfBS)(functions guestAst)=true/\ excludes_site YfBQ YfBS prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YfBT {F}(en s:state 64 F)site xs:code en=Yi ->reached prologue en site s ->YJ site(strlit "log_append")xs ->exists p caller args ls rt,reached prologue en p caller/\YfBJ p=true/\ YJ p emit_name args/\QJ.entry_call caller emit_name args emit_body ls rt/\ reached emit_body(set_locals ls(dec_clock caller))site s.
Proof.
intros Code Visit Called.
assert(Target:append_mark site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct append_needs_emit as(Closed&Start&Sites).
assert(Past:YfA emit_mark append_mark YfBS site=false).
{ destruct site;cbn[append_mark YfA]in*;try discriminate Target;rewrite Target;cbn[negb andb];try reflexivity.
rewrite orb_false_r;apply bool_decide_spec in Target;subst m0.
unfold emit_mark;repeat match goal with|-context[match ?x with _=>_ end]=>is_var x;destruct x;try reflexivity end;rewrite ?Bool.andb_false_r;reflexivity. }
destruct(Yfu _ _ _ Closed _ _ _ _ Code Start Past Visit)as(q&inner&Mark&Prefix&Suffix).
pose proof(Yc7 _ _ _ _ _ Code Prefix Mark)as Member.
rewrite Sites in Member;destruct Member as[<-|[]].
destruct append_emit_incoming as(Decl&Parents&Root&Off&NoBound&Clean).
destruct(Ygm emit_mark(fun _=>false)emitting Decl Parents prologue en inner _ Code Root Off Prefix Mark)as(p&caller&Path&_& [No|(f&args&ls&rt&Name&Here&Entry& ->)]); [discriminate No|].
apply bool_decide_spec in Name;subst f.
exists p,caller,args,ls,rt;split;[exact Path|split;[|auto]].
pose proof(YaR _ _ NoBound prologue en p caller Code Clean Path)as Ordinary.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_]; [reflexivity|discriminate Ordinary].
Qed.
Definition YfBU(p:prog 64):bool:=match p with Seq head tail=>append_mark head&&negb(append_mark tail)|_=>false end.
Local Example append_parent_checked:forallb(Yrq append_mark(fun _=>false))(functions guestAst)=true/\ forallb(YaD(Yiw append_mark YfBU)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw append_mark YfBU)(fun _=>true)emit_body=true/\ append_mark emit_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfBV {F}(en s:state 64 F)site xs:code en=Yi ->reached emit_body en site s ->YJ site(strlit "log_append")xs ->exists p,reached emit_body en p s/\YfBU p=true.
Proof.
intros Code Visit Called.
assert(Mark:append_mark site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct append_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygm append_mark YfBU(fun _=>false)Decl Parents emit_body en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YfBU]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YfBU;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
End QbBK.
Module QbBL.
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
Import Qbt QfV QT QU Qav QaO QaK Qbs QbP Qax QbBK Qaf Qaq QJ Qab QY QN QRz QG Qad.
Open Scope N_scope.
Local Definition YNM:=Yh guestFn_emit_transfer_log.
Definition YfBW:=match YNM with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ suffix)))=>suffix|_=>Skip end.
Local Definition YfBX:prog 64:=Store(increment(strlit "log")(n2w 0)) (Var Global(strlit "vm_system_address")).
Local Definition YfBY:prog 64:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)] (Seq YfBX YfBW).
Local Definition YfBZ:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip.
Local Example emitter_prefix_shape:YNM=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")] (Seq YfBZ YfBY).
Proof. reflexivity. Qed.
Local Definition YfBa f:=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "u256_is_zero") ||bool_decide(f=strlit "trap_with").
Local Example before_payload_closed:forallb(YaD YfBU YfBa)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YNM YfBW evaluate.
Local Lemma YfBb {F} key sh f args tail(en s:state 64 F)q:code en=Yi ->YfBa f=true ->YfBU(DecCall key sh f args tail)=false ->reached(DecCall key sh f args tail)en q s ->YfBU q=true ->exists b ls rt value done_,QJ.entry_call en f args b ls rt/\ evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return value),done_) /\ child_run(DecCall key sh f args tail)en tail(set_var key value(set_locals(locals en)done_)) /\ reached tail(set_var key value(set_locals(locals en)done_))q s.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ before_payload_closed _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaR _ _ before_payload_closed body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No;congruence.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Step|exact Rest]]].
Qed.
Local Lemma YfBc {F} first tail(en s:state 64 F)q:code en=Yi ->YfBU(Seq first tail)=false ->excludes_site YfBU YfBa first=true ->reached(Seq first tail)en q s ->YfBU q=true ->exists mid,evaluate(first,en)=(None,mid) /\reached tail mid q s.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaR _ _ before_payload_closed _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.
Local Lemma YfBd {F}(s t:state 64 F):evaluate(YfBZ,s)=(None,t) ->t=s.
Proof.
intro Run;unfold YfBZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;try(destruct(_<=?_)in Run);congruence.
Qed.
Theorem YfBe input ctxt initial k en q s a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start YNM en ->scratchStart<=w2n a ->reached YNM en q s ->YfBU q=true ->exists entry log,reached QG.entry_call start YfBW entry/\ reached YfBW entry q s/\ Ya entry(strlit "log")log/\w2n log+40<=scratchStart/\ memory entry a=memory en a.
Proof.
intros D start Code Visit High Within Mark.
pose proof(YN _ _ Code _ _ Visit)as Ce.
rewrite emitter_prefix_shape in Visit,Within.
destruct(YfBb(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")] (Seq YfBZ YfBY)en s q Ce eq_refl eq_refl Within Mark)as(b&ls&rt&value&tested&TestEntry&Test&Step&Rest).
pose proof TestEntry as(vs&Args&Lookup&Tick);rewrite Ce in Lookup.
pose proof(@Yt3 _ 2(strlit "u256_is_zero")eq_refl vs b ls rt Lookup(set_locals ls(dec_clock en))tested _ Ce Test)as Pure.
assert(TestMem:memory tested=memory en)by exact(f_equal fst Pure).
lazymatch type of Rest with reached _ ?st _ _=>set(guard_entry:=st)in*end.
assert(Cguard:code guard_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)Ce).
destruct(YfBc YfBZ YfBY guard_entry s q Cguard eq_refl eq_refl Rest Mark)as(mid&Guard&Reserve).
assert(AtReserve:reached QG.entry_call start YfBY mid).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit Step)(seq_right_run _ _ _ _ Guard)). }
pose proof(YN _ _ Code _ _ AtReserve)as Cm.
destruct(YdbO input ctxt initial k(strlit "log")One[Const(n2w 40)] (Seq YfBX YfBW)mid D AtReserve)as(hp&Ptr&_&Upper&_).
destruct(YfBb(strlit "log")One(strlit "alloc")[Const(n2w 40)] (Seq YfBX YfBW)mid s q Cm eq_refl eq_refl Reserve Mark)as(body&sl&sh&v&allocated&AllocEntry&Allocation&AllocStep&Body).
pose proof AllocEntry as(values&Operands&L&Clock);injection Operands as<-.
rewrite Cm in L;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(Yd8(set_locals sl(dec_clock mid))allocated(n2w 40)v Cm Narg Allocation)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yac hp(n2w 40)))in Room.
change(w2n(Yac hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with reached _ ?st _ _=>set(first_store:=st)in*end.
assert(Cstore:code first_store=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm).
destruct(YfBc YfBX YfBW first_store s q Cstore eq_refl eq_refl Body Mark)as(entry&StoreRun&Suffix).
pose proof(reached_child _ _ _ _ _ _ AtReserve AllocStep)as AtStore.
assert(AtWord:reached QG.entry_call start YfBX first_store)by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:YiN first_store(strlit "vm_system_address")).
{ apply(Yse _ _ _ _ _ AtWord).
change(YiN initial(strlit "vm_system_address")).
refine(Y5x _ guestAst _ initial false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address&Address).
assert(Destination:Ya first_store(strlit "log")hp).
{ unfold first_store,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbT first_store entry(increment(strlit "log")(n2w 0)) (Var Global(strlit "vm_system_address"))(hp+n2w 0)%w address(Ybj first_store _ hp(n2w 0)Destination)Address StoreRun)as(_&_&Keep).
assert(Outside:a<>hp)by(intro Eq0;apply(f_equal w2n)in Eq0;lia).
exists entry,hp;split;[exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun))|].
split;[exact Suffix|split;[|split;[lia|]]].
- unfold Ya in*;rewrite(proj1(Ybr _ _ _ _ StoreRun));exact Destination.
- rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory allocated a=memory en a);rewrite Same.
change(memory mid a=memory en a);rewrite(YfBd _ _ Guard).
exact(f_equal(fun m=>m a)TestMem).
Qed.
Import Qil QiK Qap QjF QdI.
Theorem YfBf input ctxt initial k en ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start prologue en ->YH ev ->Yhy en ev a ->scratchStart<=w2n a -> (forall cell,w2n a<w2n cell ->YxS en cell) -> (forall entry log p s cell,reached QG.entry_call start YfBW entry ->Ya entry(strlit "log")log ->w2n log+40<=scratchStart ->scratchStart<=w2n cell ->reached YfBW entry p s ->YfBU p=true ->memory s cell=memory entry cell) ->forall site s xs,reached prologue en site s ->YJ site(strlit "log_append")xs ->Yhy s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer Payload site s xs Visit Append.
pose proof(YN _ _ Code _ _ Root)as Ce.
destruct(YfBT en s site xs Ce Visit Append)as(p&caller&args&ls&rt&AtCall&MarkCall&Here&Enter&Inside).
pose proof(YfBP input ctxt initial k en p caller ev a D Root Record Fresh Transfer Above AtCall MarkCall)as Initial.
apply(YuF caller s ev a Record Initial).
intros cell Later.
set(entered:=set_locals ls(dec_clock caller))in*.
assert(Centered:code entered=Yi)by exact(YN prologue en Ce _ _ AtCall).
assert(Invoke:child_run p caller YNM entered).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtCall)Invoke)as Actual.
destruct(YfBV entered s site xs Centered Inside Append)as(q&Before&Mark).
assert(High:scratchStart<=w2n cell)by lia.
destruct(YfBe input ctxt initial k entered q s cell D Code Actual High Before Mark)as(t&log&Start&Path&Log&Fit&Prefix).
rewrite(Payload t log q s cell Start Log Fit High Path Mark),Prefix;reflexivity.
Qed.
Import QaB.
Local Definition YfBg p:=YfBU p&&negb(Ylo "log_append" p).
Local Example emitter_append_form_checked:forallb(YaD YfBg(fun _=>true))(functions guestAst)=true/\ excludes_site YfBg(fun _=>true)YfBW=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfBh {F}(en s:state 64 F)p:code en=Yi ->reached YfBW en p s ->YfBU p=true ->Ylo "log_append" p=true.
Proof.
intros Code Visit Mark;destruct emitter_append_form_checked as(Closed&Safe).
pose proof(YaR _ _ Closed _ _ _ _ Code Safe Visit)as Form.
unfold YfBg in Form;rewrite Mark in Form;apply Bool.negb_false_iff;exact Form.
Qed.
End QbBL.
Module QbBM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qk2 QBx Qr8 QKJ QLB QG0 QzX QEr Qayt Qf2 Qeh QdF Qab QfV QRz QJ Qaq Qaf QY QG QN QT QbI Qav Qs9 Qrv SiteTracker Qca Qq3 SiteEm QbP Qax Qfv QaA QaO QaK QU Qad Qbt Qc0.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition YfBi:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0))) (panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition YfBj:prog 64:=Store(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])(Var Global(strlit "vm_system_address")).
Local Definition YSM:=match emit_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Local Definition YfBk:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)] (Seq YfBj YSM).
Local Example emit_lexical_path:emit_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")] (Seq YfBi YfBk).
Proof. reflexivity. Qed.
Local Definition summarized(_:funname):bool:=true.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition ordinary(_:funname):bool:=false.
Local Definition YfBl f args:=if bool_decide(f=strlit "log_append")then Some[]else wreq1 f args.
Local Definition emit_calls:=map strlit["alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition YfBm:senv:=[(strlit "log",One)].
Local Definition YfBn:renv:=[(strlit "log",40)].
Local Definition YfBo:=let fs:=call_closure 5000[] [emit_name]in fun f=>memb f fs.
Local Definition YfBp p:=negb(YeQz p).
Local Definition YfBq(p:prog 64):bool:=match p with Store dst _=>match Ykr dst with Some _=>true|_=>false end|_=>false end.
Local Example emit_checked:chk summarized YfBl no_span ordinary[]YfBm YfBn[]YSM=true/\ forallb(fun f=>memb f emit_calls)(Qca.callees YSM)=true/\ forallb(fun p=>negb(YfBq p))(Qca.subs YSM)=true/\ excludes_site YfBp YfBo YSM=true/\ YqZ YSM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example emit_handlers_checked:forallb(YaD YfBp YfBo)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example emit_quiet:YeU emit_name=true.
Proof. vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example emit_decl:FLOOKUP Yi emit_name=Some([(strlit "sender",One);(strlit "recipient",One); (strlit "amount",Comb[One;One;One;One])],(emit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[YfBo].
Local Opaque Yi emit_body YSM.
Local Lemma YfBr {F}(en:state 64 F)b entry p s:act summarized YSM en b entry p s ->lreach YSM en p s.
Proof. destruct 1;[assumption|discriminate]. Qed.
Local Lemma YfBs input ctxt initial k scope origin en base a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin YSM en ->code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->scratchStart<=w2n a -> (forall p s,reached YSM en p s ->YeQz p=true) /\ (forall p s,lreach YSM en p s ->local_store_frame a p s) /\ (forall p s f actual bd als art,lreach YSM en p s ->YJ p f actual ->f<>strlit "log_append" ->QJ.entry_call s f actual bd als art ->YpO a s bd als).
Proof.
intros Decls Parent Actual Code Base Span Above.
assert(Alloc:forall key sh es tail s,lreach YSM en(DecCall key sh(strlit "alloc")es tail)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros key sh es tail s At.
destruct(YdbO input ctxt initial k key sh es tail s Decls(reached_trans _ _ _ _ _ _ Parent(reached_trans _ _ _ _ _ _ Actual(Y8 _ _ _ _ At))))as(hp&Ptr&_&Upper&_);exists hp;auto. }
destruct emit_checked as(Syntax&Names&NoActive&Handlers&Safe).
assert(Hd:scratchStart<dimword 64)by(pose proof Yq3;lia).
assert(Globals:forall p s,lreach YSM en p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Checked:forall p s,lreach YSM en p s ->exists se env ix,chk summarized YfBl no_span ordinary[]se env ix p=true/\ okH scratchStart env s/\okIx ix s/\sok se s).
{ intros p s At.
exact(Ydho summarized YfBl no_span ordinary[]scratchStart YSM en Code Hd(N.le_refl _)Alloc Globals YfBm YfBn[]p s Syntax ltac:(intros key size ptr[Eq|Bad]Read;[|contradiction];injection Eq as<- <-;unfold Ya in Base;rewrite Base in Read;injection Read as<-;exact Span)(okIx_nil en)ltac:(intros key shape Eq;unfold YfBm in Eq;cbn[sget]in Eq;destruct(bool_decide _)eqn:Hit;[|discriminate Eq];apply bool_decide_spec in Hit;subst key;injection Eq as<-;exists(ValWord base);exact(conj Base eq_refl))At). }
split.
{ intros p s At.
pose proof(YaR _ _ emit_handlers_checked _ _ _ _ Code Handlers At)as No.
apply Bool.negb_false_iff;exact No. }
split.
- intros p s Lex.
destruct(Checked p s Lex)as(se&env&ix&Valid&Room&Indices&Shapes).
destruct p;try exact Logic.I.
+intros dst v Address Value.
pose proof(proj1(forallb_forall _ _)NoActive _(lreach_sub _ _ _ _ Lex))as Off.
apply Bool.negb_true_iff in Off.
assert(No:Ykr e=None).
{ cbn[YfBq]in Off;destruct(Ykr e);congruence. }
apply Y1M;exact(N.le_trans _ _ _(Ydhp summarized YfBl no_span ordinary[]scratchStart se env ix e e0 s dst v Hd Valid No Room Indices(Globals _ _ Lex)Shapes Address Value)Above).
+intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(Ydhq summarized YfBl no_span ordinary[]scratchStart se env ix e e0 s dst Hd Valid Room Indices(Globals _ _ Lex)Address);lia.
- intros p s f actual bd als art Lex Called Apart Enter.
pose proof(Ydb YSM en p s Code Lex)as Cs.
pose proof(YsY _ _(proj1(forallb_forall _ _)Names f(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Called)))as Known.
destruct(Checked p s Lex)as(se&env&ix&Valid&Room&Indices&Shapes).
destruct(Ydhs summarized YfBl no_span ordinary[]scratchStart env ix f actual s Hd(Ydhr summarized YfBl no_span ordinary[]se env ix p f actual Valid Called)eq_refl Room Indices(Globals _ _ Lex))as(rs&Need&Fits).
cbn[emit_calls map In]in Known;destruct Known as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+intros outcome last Eval _;exact(YeRJ s last(strlit "alloc")actual bd als art outcome Cs eq_refl Enter Eval a).
+apply(YHM s _ actual bd als art a Cs Enter).
exact(Ydiq s actual bd als art scratchStart rs Cs Enter Need Fits Yq3 a Above).
+apply(YHM s _ actual bd als art a Cs Enter).
exact(Ydip s actual bd als art scratchStart rs Cs Enter Need Fits Yq3 a Above).
+apply(YHM s _ actual bd als art a Cs Enter).
exact(YeRT s(strlit "u256_to_be32")actual bd als art scratchStart rs ltac:(cbn[YeRL map In];auto)Cs Enter Need Fits(N.le_refl _)Hd a Above).
+contradiction Apart;reflexivity.
Qed.
Local Lemma YfBt input ctxt initial k scope origin en t base ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin YSM en ->code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->scratchStart<=w2n a -> (forall p s actual bd als art,reached scope origin p s ->YJ p(strlit "log_append")actual ->code s=Yi ->QJ.entry_call s(strlit "log_append")actual bd als art ->YpO a s bd als) ->evaluate(YSM,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decls Parent Actual Code Base Span Above Log Run.
destruct(YfBs input ctxt initial k scope origin en base a Decls Parent Actual Code Base Span Above)as(Handlers&Stores&Calls).
refine(YeR3 summarized YSM en a Code(proj2(proj2(proj2(proj2 emit_checked))))Handlers _ _(Some(panSem.Return ret))t Run Logic.I).
- intros b entry p s At;exact(Stores p s(YfBr en b entry p s At)).
- intros b entry p s f actual bd als art At Called Sum Enter.
pose proof(YfBr en b entry p s At)as Lex.
destruct(decide(f=strlit "log_append"))as[->|Apart].
+exact(Log p s actual bd als art(reached_trans _ _ _ _ _ _ Actual(Y8 _ _ _ _ Lex))Called(Ydb YSM en p s Code Lex)Enter).
+exact(Calls p s f actual bd als art Lex Called Apart Enter).
Qed.
Local Lemma YfBu {F}(s t:state 64 F)r:evaluate(YfBi,s)=(r,t) ->memory t=memory s.
Proof.
unfold YfBi;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[=_<-];reflexivity].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];try destruct(_<=?_);intros[=_<-];reflexivity.
Qed.
Theorem YfBv input ctxt initial k scope origin site caller args body ls rt a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin site caller ->YJ site emit_name args ->code caller=Yi ->QJ.entry_call caller emit_name args body ls rt ->scratchStart<=w2n a -> (forall p s actual bd als art,reached scope origin p s ->YJ p(strlit "log_append")actual ->code s=Yi ->QJ.entry_call s(strlit "log_append")actual bd als art ->YpO a s bd als) ->YpO a caller body ls.
Proof.
intros Decls Parent Visit Here Code Entry Above Log r t Run Flow.
destruct(YcD caller t emit_name args body ls rt r Code emit_quiet Entry Run Flow)as(ret& ->).
pose proof Entry as(vs&Operands&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,emit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
set(en:=set_locals ls(dec_clock caller)).
set(start:=set_clock k initial)in*.
assert(Actual:reached scope origin emit_body en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller emit_name args _ ls rt Here Entry)). }
rewrite emit_lexical_path in Actual,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Actual Run)as(values&body&als&art&test&z&finish&Args&Look&_&Pure&Rest&Tail&LastFrame&_).
change(memory(Yj t)a=memory caller a);rewrite LastFrame.
change(code en=Yi)in Code.
rewrite Code in Look.
pose proof(@Yt3 _ 2(strlit "u256_is_zero")eq_refl values body als art Look(set_locals als(dec_clock en))z _ Code Pure)as Arithmetic.
assert(Before:memory z=memory caller)by exact(f_equal fst Arithmetic).
lazymatch type of Tail with evaluate(_,?st)=_=>set(guard_entry:=st)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YfBi,guard_entry))as[[outcome|]mid]eqn:Guard.
{ injection Tail as _<-;change(memory mid a=memory caller a).
rewrite(YfBu guard_entry mid _ Guard);exact(f_equal(fun m=>m a)Before). }
assert(AtAlloc:reached scope origin YfBk mid).
{ exact(reached_child _ _ _ _ _ _ Rest(seq_right_run _ _ _ _ Guard)). }
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard) (eq_trans(evaluate_code_invariant _ _ _ _ Pure)Code)). }
change(reached scope origin(DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)](Seq YfBj YSM))mid)in AtAlloc.
destruct(YdbO input ctxt initial k(strlit "log")One[Const(n2w 40)] (Seq YfBj YSM)mid Decls(reached_trans _ _ _ _ _ _ Parent AtAlloc))as(hp&Ptr&_&Upper&_).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtAlloc Tail)as(xs&b&sl&sh&value&alloc&after&Aa&Ll&_&Allocation&AtStore&Body&AfterFrame&_).
change(memory(Yj finish)a=memory caller a);rewrite AfterFrame.
injection Aa as<-.
rewrite Cm in Ll.
destruct(Yed _ _ _ _ _ _ _ _ Yey Ll)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(Yd8(set_locals sl(dec_clock mid))alloc(n2w 40)value Cm Narg Allocation)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yac hp(n2w 40)))in Room.
change(w2n(Yac hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(allocated:=st)in*end.
destruct(YdO _ _ _ _ _(fun s t value E=>Qc0.no_return_sound(YfBj,s)eq_refl _ _ E value eq_refl)Body)as(next&StoreRun&End).
assert(AtWord:reached scope origin YfBj allocated)by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:YiN allocated(strlit "vm_system_address")).
{ apply(Yse _ _ _ _ _(reached_trans _ _ _ _ _ _ Parent AtWord));change(YiN initial(strlit "vm_system_address")).
refine(Y5x _ guestAst _ initial false _ Decls _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address&Address).
assert(Destination:Ya allocated(strlit "log")hp).
{ unfold allocated,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(AtNext:reached scope origin YSM next)by exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun)).
destruct(YbT allocated next(Op asm.Add[Var Local(strlit "log");Const(n2w 0)]) (Var Global(strlit "vm_system_address")) (hp+n2w 0)%w address(Ybj allocated _ hp(n2w 0)Destination)Address StoreRun)as(_&_&Keep).
assert(Outside:a<>hp).
{ intro Eq0;apply(f_equal w2n)in Eq0;lia. }
assert(DestinationNext:Ya next(strlit "log")hp).
{ unfold Ya in*;rewrite(proj1(Ybr _ _ _ _ StoreRun));exact Destination. }
assert(CodeNext:code next=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun) (eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm)). }
change(memory after a=memory caller a).
rewrite(YfBt input ctxt initial k scope origin next after hp ret a Decls Parent AtNext CodeNext DestinationNext ltac:(lia)Above Log End).
rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory alloc a=memory caller a);rewrite Same.
change(memory mid a=memory caller a).
rewrite(YfBu guard_entry mid None Guard).
exact(f_equal(fun m=>m a)Before).
Qed.
Import QhI QbBI QaB.
Local Definition append_mark:=Ylo "log_append".
Local Definition YfBw f:=bool_decide(f=strlit "alloc").
Local Definition YfBx(p:prog 64):bool:=match p with|Store _ _=>true|Call(Some(None,None))f _=>negb(bool_decide(f=strlit "log_append")) |_=>false end.
Local Definition YfBy:=let fs:=call_closure 5000[](Qca.callees YSM)in fun f=>memb f fs.
Local Example emit_append_prefix_checked:forallb(YaD append_mark YfBy)(functions guestAst)=true/\ checked_spine append_mark YfBy YSM=true/\ lexical_spine_frame_check append_mark YfBx YfBw YSM=true.
Proof.
Local Transparent YSM.
vm_compute;repeat split;reflexivity.
Qed.
Local Lemma YfBz input ctxt initial k scope origin en base a p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)scope origin ->reached scope origin YSM en ->code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->scratchStart<=w2n a ->reached YSM en p s ->append_mark p=true ->memory s a=memory en a.
Proof.
intros D Parent Actual Code Base Span Above At Mark.
destruct emit_append_prefix_checked as(Closed&Path&Checked).
destruct(YfBs input ctxt initial k scope origin en base a D Parent Actual Code Base Span Above)as(Handlers&Stores&Calls).
pose proof(YX0 append_mark YfBy Closed YSM Path en s p Code At Mark)as Steps.
refine(YfB0 append_mark YfBx YfBw YSM en a _ _ YSM en s p Checked(lr0 _ _)Steps).
- intros atom u t Visit Atomic Run.
destruct atom;cbn[YfBx]in Atomic;try discriminate Atomic.
+exact(YeR1 a(Store e e0)u eq_refl eq_refl(Stores _ _ Visit)ltac:(intros q v Edge;inversion Edge)ltac:(intros f args bd ls rt Here;contradiction)None t Run Logic.I).
+destruct o as[[dst handler]|];try discriminate Atomic.
destruct dst,handler;try discriminate Atomic.
apply Bool.negb_true_iff in Atomic.
refine(YeR1 a(Call(Some(None,None))m l)u eq_refl eq_refl(Stores _ _ Visit)_ _ None t Run Logic.I).
*intros q v Edge;inversion Edge.
*intros f args bd ls rt Here Entry.
exact(Calls _ _ f args bd ls rt Visit Here ltac:(destruct Here as[->_];intro Eq;rewrite(proj2(bool_decide_spec _)Eq)in Atomic;discriminate Atomic)Entry).
- intros key sh f args tail u bd ls rt value mid Visit Alloc Entry Run.
apply bool_decide_spec in Alloc;subst f.
exact(Calls _ _(strlit "alloc")args bd ls rt Visit(conj eq_refl eq_refl)ltac:(discriminate)Entry _ _ Run Logic.I).
Qed.
Import QbBL QjF QiK QdI Qap Qil.
Theorem YfC0 input ctxt initial k en ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in code start=Yi ->reached QG.entry_call start prologue en ->YH ev ->Yhy en ev a ->scratchStart<=w2n a -> (forall cell,w2n a<w2n cell ->YxS en cell) ->forall site s xs,reached prologue en site s ->YJ site(strlit "log_append")xs ->Yhy s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer.
refine(YfBf input ctxt initial k en ev a D Code Root Record Fresh Above Transfer _).
intros entry log p s cell Visit Log Fits High Path Mark.
pose proof(YN _ _ Code _ _ Visit)as Ce.
pose proof(YfBh entry s p Ce Path Mark)as Append.
assert(Suffix:YfBW=YSM)by reflexivity.
rewrite Suffix in Visit,Path.
exact(YfBz input ctxt initial k QG.entry_call start entry log cell p s D(reached_root _ _)Visit Ce Log Fits High Path Append).
Qed.
End QbBM.
Module QGe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qae.
Import QZ Qaa.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qad SiteTracker Qjy Qwy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qa1 QaB Qvq QeS QcI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QoD Qb11 Qaey Qvq QeS Qjy QaB Qa4 QEV.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma dcall_ret {F} k sh f args p(s t:state 64 F)r:evaluate(DecCall k sh f args p,s)=(r,t) ->(r=None \/exists v0,r=Some(panSem.Return v0)) ->exists b ls rt v u z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\ evaluate(p,set_var k v(set_locals(locals s)u))=(r,z) /\memory t=memory z/\globals t=globals z/\code t=code z/\ (forall x,x<>k ->FLOOKUP(locals t)x=FLOOKUP(locals z)x).
Proof.
intros E Rr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
lazymatch type of E with context[evaluate(p,?st)]=>destruct(evaluate(p,st))as[o z]eqn:P in E end;injection E as<- <-.
exists b,ls,rt,v,u,z;repeat split;try assumption;try reflexivity.
intros x Nx;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)k); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(k=x));congruence.
Qed.
Lemma YfC1 {F}(s:state 64 F)k p off:FLOOKUP(locals s)k=Some(ValWord p) ->eval s(Op asm.Add[Var Local k;Const(n2w off)])=Some(ValWord(p+n2w off)%w).
Proof. intro P;cbn[eval extra.OPT_MMAP];rewrite P;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YfC2 {F}(s:state 64 F)k p off v c:FLOOKUP(locals s)k=Some(ValWord p) ->eval s(panLang.Load One(Op asm.Add[Var Local k;Const(n2w off)]))=Some v ->Yl s p off=panSem.Word c ->v=ValWord c.
Proof.
intros P E Cell;destruct(Y0j _ _ _ _(YfC1 s k p off P)E)as(x& -> &M).
change(Yl s p off=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
  Lemma YfC3 {F} k off ve(s t:state 64 F)r(p a:word 64):evaluate(panLang.Store(Op asm.Add[Var Local k;Const(n2w off)])ve,s)=(r,t) ->FLOOKUP(locals s)k=Some(ValWord p) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->a<>(p+n2w off)%w -> (r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E P Vw Ne;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)]; [split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YfC1 s k p off P)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
assert(Mi:misses_words a(p+n2w off)%w(flatten(ValWord w)))by(cbn;split;[exact Ne|exact I]).
exact(YEB _ _ _ _ _ _ Mi M).
Qed.
  Theorem YfC4 {F}(s t:state 64 F)(lw ew bw nw cw hp a:word 64)ret:code s=Yi ->FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Hpl Ha Away E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Ne:forall off,off<24 ->a<>(lw+n2w off)%w).
{ intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv&u1&Env&E3& ->).
pose proof(YfC2 _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv&u2&Ecv&E4& ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite YuO by discriminate;exact Ll).
pose proof(YfC2 _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !YuO by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !YuO by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite YuO by discriminate;exact(Ypo _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(Ypo _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaG in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew)).
{ destruct(YdOK _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);[|repeat split;assumption].
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba&lsa&rta&va&za&z1&Ena&Eba&Ecn&Mw&Gw&Cw&Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
destruct(YdO5 x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hpl)))Eba)as(pp& -> &Fl&Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yo1 x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(Yd8 en za bytes(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&_&_&_&_&Mza&Gza)end.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite YuO by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(Ypo _ _ _).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2&Emc&Est).
destruct(call_none _ _ _ _ Emc)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Bfit:w2n(ew*nw)%w=w2n ew*w2n nw/\w2n bytes=w2n ew*w2n cw*2).
{ unfold bytes;split;rewrite ?word_mul_n2w_w2n||idtac;unfold word_mul;rewrite ?w2n_n2w;rewrite ?N.mod_small;try lia;change(w2n(n2w 2:word 64))with 2;rewrite ?w2n_n2w,?N.mod_small;nia. }
assert(Av:YdN8 m1[Var Local(strlit "np");panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w 0)]);Panop Mul[Var Local(strlit "esz");Var Local(strlit "n")]]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval extra.OPT_MMAP]in A1,A3;rewrite Ldm in A1;rewrite(Lm(strlit "esz")),(Lm(strlit "n"))in A3 by discriminate;rewrite Le2,Ln2 in A3;injection A1 as<-;cbn in A3;injection A3 as<-.
destruct Bfit as(B1&B2);rewrite B1;rewrite B2 in Bd;change scratchStart with 2952790016 in*;rewrite Dw in*.
assert(Mle:w2n ew*w2n nw<=w2n ew*w2n cw)by(apply N.mul_le_mono_l;exact Ncap).
split;[lia|split;[lia|left;lia]]. }
pose proof(YdON m1 zm _ bm lsm rtm _ a Cm1 Enm Av Ebm)as Mz.
set(m3:=set_locals(locals m1)zm)in Est.
assert(Lm3:forall k,FLOOKUP(locals m3)k=FLOOKUP(locals m1)k)by(intros;reflexivity).
destruct(seq_none _ _ _ _ Est)as(m4&Es1&Es2).
destruct(YfC3 _ 0 _ _ _ _ lw a Es1 ltac:(rewrite Lm3,Lm by discriminate;exact Ll2)(YdhL _ _ _ ltac:(rewrite Lm3;exact Ldm))(Ne 0 ltac:(lia)))as(_&M4&L4&G4&C4).
destruct(YfC3 _ 16 _ _ _ _ lw a Es2 ltac:(rewrite L4,Lm3,Lm by discriminate;exact Ll2)ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite L4,Lm3,(Lm(strlit "cap"))in V by discriminate;rewrite Lc2 in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 16 ltac:(lia)))as(_&M5&L5&G5&C5).
split;[rewrite Mw,M5,M4;unfold m3;cbn[memory set_locals];rewrite Mz,Mm1;reflexivity|].
split;[rewrite Cw,C5,C4;unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1|].
repeat split;rewrite Lw by discriminate;rewrite L5,L4,Lm3,Lm by discriminate;assumption. }
destruct Inv as(Mw&Cw&Llw&Lnw&Lew).
destruct(YNu _ _ _ _ _ E6)as[Es|(m4&Es&Er)]; [destruct(YfC3 _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 8 ltac:(lia)))as[[Q|Q]_];discriminate Q|].
destruct(YfC3 _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 8 ltac:(lia)))as(_&M4&_).
destruct(YdhK _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;exact Mw.
Qed.
Lemma YfC5(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Lemma YfC6(ew cw:word 64):w2n ew*(2*w2n cw)+32<dimword 64 ->w2n(ew*cw*n2w 2)%w=w2n ew*w2n cw*2.
Proof.
intro Fit;assert(P1:w2n ew*w2n cw<dimword 64)by nia.
rewrite YfC5;rewrite(YfC5 ew cw P1);[change(w2n(n2w 2:word 64))with 2;reflexivity|change(w2n(n2w 2:word 64))with 2;nia].
Qed.
Lemma YfC7 {F}(s:state 64 F)e1 e2 v:eval s(Op asm.Add[e1;e2])=Some v ->exists w1 w2,eval s e1=Some(ValWord w1) /\eval s e2=Some(ValWord w2) /\v=ValWord(w1+w2)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e1)as[[[w1]| |]|];destruct(eval s e2)as[[[w2]| |]|];cbn;intro H;try discriminate H.
injection H as<-;exists w1,w2;repeat split;rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma return_value {F} ex(s t:state 64 F)v:evaluate(panLang.Return ex,s)=(Some(panSem.Return v),t) ->eval s ex=Some v/\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[w|]eqn:W;[|discriminate E].
repeat(match type of E with context[if ?c then _ else _]=>destruct c end);try discriminate E;injection E as<- <-;split;reflexivity.
Qed.
  Theorem YfC8 {F}(s t:state 64 F)(lw ew bw nw cw hp:word 64)ret:code s=Yi ->FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->YecG t hp/\exists base,ret=ValWord(base+nw*ew)%w/\ ((base=bw/\w2n nw<w2n cw) \/(w2n hp<=w2n base/\w2n base+w2n ew*w2n cw*2<=w2n Yy)).
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Al Hl E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Here:forall x:state 64 F,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->YecG x hp)by(intros x Hx;exists hp;repeat split;[exact Hx|exact Al|lia|exact Hl]).
assert(St:forall de ve(x y:state 64 F)r,evaluate(panLang.Store de ve,x)=(r,y) ->globals y=globals x)by(intros de ve x y r Es;destruct(store_step _ _ _ _ _ Es)as[(_& ->)|(_&d0&v0&m0&_&_&_& ->)];reflexivity).
assert(Ne:forall off,off<24 ->forall o2,o2<24 ->off<>o2 ->(lw+n2w off)%w<>(lw+n2w o2)%w).
{ intros off O o2 O2 D Eq;apply(f_equal w2n)in Eq;rewrite!Yq in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv&u1&Env&E3& ->).
pose proof(YfC2 _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv&u2&Ecv&E4& ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite YuO by discriminate;exact Ll).
pose proof(YfC2 _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[globals set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !YuO by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !YuO by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite YuO by discriminate;exact(Ypo _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(Ypo _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaG in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:YecG w hp/\code w=Yi/\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\ FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew) /\ exists base,Yl w lw 0=panSem.Word base/\((base=bw/\w2n nw<w2n cw) \/(w2n hp<=w2n base/\w2n base+w2n ew*w2n cw*2<=w2n Yy))).
{ destruct(YdOK _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ nw cw Ln2 Lc2)in G2;injection G2 as G2.
2:{ assert(Lt:w2n nw<w2n cw).
{ destruct(nw<+cw)%w eqn:Q;[exact(proj1(WORD_LO nw cw)Q)|exfalso].
cbn in G2;rewrite Z2 in G2;apply(f_equal w2n)in G2;vm_compute in G2;discriminate G2. }
split;[exact(Here x2 Hp2)|repeat split;try assumption].
exists bw;split;[exact C0|left;split;[reflexivity|exact Lt]]. }
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba&lsa&rta&va&za&z1&Ena&Eba&Ecn&Mw&Gw&Cw&Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdO5 x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hl)))Eba)as(pp& -> &Fl&Bd).
destruct(Yo1 x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>destruct(Yd8 en za bytes(ValWord pp)(C2:code en=Yi)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)as(hq&Pq&Room&Upper&_&Mza&Gza)end.
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hq))in Pq;rewrite Hp2 in Pq;injection Pq as<-.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite YuO by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(Ypo _ _ _).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2&Emc&Est).
destruct(call_none _ _ _ _ Emc)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Pk:preserves_key(strlit "heap_ptr")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
pose proof Enm as(vsm&_&Lkm&_);rewrite Cm1 in Lkm.
pose proof(YbM(strlit "heap_ptr")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock m1))zm _ Cm1 Ebm)as Kz.
set(m3:=set_locals(locals m1)zm)in Est.
destruct(seq_none _ _ _ _ Est)as(m4&Es1&Es2).
assert(Ll3:FLOOKUP(locals m3)(strlit "l")=Some(ValWord lw))by(unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;exact Ll2).
destruct(store_step _ _ _ _ _ Es1)as[(Q&_)|(_&d1&v1&mm1&D1&V1&M1& ->)];[discriminate Q|].
rewrite(YfC1 m3 _ lw 0 Ll3)in D1;injection D1 as<-.
cbn[eval]in V1;unfold m3 in V1;cbn[locals set_locals]in V1;rewrite Ldm in V1;injection V1 as<-.
destruct(store_step _ _ _ _ _ Es2)as[(Q&_)|(_&d2&v2&mm2&D2&V2&M2& ->)];[discriminate Q|].
rewrite(YfC1(set_memory mm1 m3)_ lw 16 Ll3)in D2;injection D2 as<-.
split.
- exists(Yac hp bytes);split;[|split;[unfold Yac;apply aligned_align|split;[pose proof(Room Hl);lia|exact Upper]]].
rewrite Gw;cbn[globals set_memory];unfold m3;cbn[globals set_locals];rewrite Kz;unfold m1;cbn[globals set_var set_locals];change(FLOOKUP(globals(set_locals(locals x2)za))(strlit "heap_ptr")=Some(ValWord(Yac hp bytes)));cbn[globals set_locals];rewrite Gza,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|exfalso;exact(Nq eq_refl)].
- split;[rewrite Cw;cbn[code set_memory];exact Cm1|| (unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1)|].
repeat split;try(rewrite Lw by discriminate;cbn[locals set_memory];unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;assumption).
exists pp;split.
+unfold Yl;rewrite Mw;cbn[memory set_memory].
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 16)%w(flatten v2)).
{ destruct(store_step _ _ _ _ _ Es2)as[(Q&_)|_];[discriminate Q|].
cbn[eval extra.OPT_MMAP]in V2;unfold m3 in V2;cbn[locals set_locals set_memory]in V2;rewrite(Lm(strlit "cap"))in V2 by discriminate;rewrite Lc2 in V2;cbn in V2;injection V2 as<-.
cbn;split;[apply(Ne 0 ltac:(lia)16 ltac:(lia));discriminate|exact I]. }
rewrite(YEB _ _ _ _ _ _ Mi M2).
exact(YdI2 _ _ _ _ _ M1).
+right;split;[exact Fl|].
assert(Bw:w2n bytes=w2n ew*w2n cw*2)by exact(YfC6 ew cw Sfit).
change scratchStart with(w2n Yy)in Bd;lia. }
destruct Inv as((h1&H1&A1&L1&U1) &Cw&Llw&Lnw&Lew&base&Cb&Base).
destruct(YNu _ _ _ _ _ E6)as[Es|(m4&Es&Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(Q&_)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(_&d1&v1&mm1&D1&V1&M1& ->)];[discriminate Q|].
rewrite(YfC1 w _ lw 8 Llw)in D1;injection D1 as<-.
destruct(return_value _ _ _ _ Er)as(Rv&Gr).
split.
- exists h1;split;[|exact(conj A1(conj L1 U1))].
cbn[globals set_locals];rewrite Gr;cbn[globals set_memory];exact H1.
- exists base;split;[|exact Base].
destruct(YfC7 _ _ _ _ Rv)as(w1&w2&E1&E2& ->).
destruct(Y0j _ _ _ _(YfC1(set_memory mm1 w)_ lw 0 Llw)E1)as(x&Ex&Mx);injection Ex as<-.
cbn[memory set_memory]in Mx.
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 8)%w(flatten v1)).
{ cbn[eval extra.OPT_MMAP]in V1;rewrite Lnw in V1;cbn in V1;injection V1 as<-.
cbn;split;[apply(Ne 0 ltac:(lia)8 ltac:(lia));discriminate|exact I]. }
rewrite(YEB _ _ _ _ _ _ Mi M1)in Mx.
change(Yl w lw 0=panSem.Word w1)in Mx;rewrite Cb in Mx;injection Mx as<-.
cbn[eval extra.OPT_MMAP locals set_memory]in E2;rewrite Lnw,Lew in E2;cbn in E2;injection E2 as<-.
reflexivity.
Qed.
Import Q9X Qe0 Qae.
Definition YfC9 f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["lst_push";"alloc";"memcpy";"trap_with"]).
Theorem YfCA {F}(s t:state 64 F)(ew lw bw nw cw lg hp:word 64)ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->Yl s ew 88=panSem.Word lw ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) -> (w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a) ->memory t a=memory s a.
Proof.
intros M Hp Al Lim Le Lg C88 C0 C8 C16 Lfit Ncap Sfit Bfit Run.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in Run;cbn[guestFn_log_append body]in Run.
destruct(dcall_ret _ _ _ _ _ _ _ _ Run(or_intror(ex_intro _ ret eq_refl)))as(bp&lsp&rtp&v&u&z&Enp&Ebp&Ecn&Mt&Gt&Ct&_).
assert(Ar:extra.OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)]);Const(n2w 8)]=Some[ValWord lw;ValWord(n2w 8)]).
{ pose proof Enp as(vs&A&_).
cbn[extra.OPT_MMAP]in A|-*.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)])))as[x|]eqn:X;[|discriminate A].
rewrite(YfC2 s _ ew 88 x lw Le X C88);reflexivity. }
assert(Dl:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct(Yo1 s _ _ bp lsp rtp _ _ _ _(proj1 M)Dl Enp Ar)as(-> & ->).
lazymatch type of Ebp with evaluate(_,?en0)=_=>set(en:=en0)in Ebp end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Lle:FLOOKUP(locals en)(strlit "l")=Some(ValWord lw))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lee:FLOOKUP(locals en)(strlit "esz")=Some(ValWord(n2w 8)))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sf8:w2n(n2w 8:word 64)*(2*w2n cw)+32<dimword 64)by(change(w2n(n2w 8:word 64))with 8;exact Sfit).
assert(Hpe:FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
destruct(YfC8 en u lw(n2w 8)bw nw cw hp v Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe Al Lim Ebp)as((stop&Pu&As&Lo&Hi) &base& -> &Base).
set(m:=set_var(strlit "slot")(ValWord(base+nw*n2w 8)%w)(set_locals(locals s)u))in Ecn.
destruct(YNu _ _ _ _ _ Ecn)as[Es|(m4&Es&Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(Q&_)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(_&dst&vv&mm&D&V&Mm& ->)];[discriminate Q|].
cbn[eval]in D;unfold m in D;rewrite Ypo in D;injection D as<-.
cbn[eval]in V;unfold m in V;rewrite YuO in V by discriminate;cbn[locals set_locals]in V;rewrite Lg in V;injection V as<-.
destruct(return_value _ _ _ _ Er)as(_&Gr).
assert(Pt:Yn t stop).
{ unfold Yn;rewrite Gt,Gr;cbn[globals set_memory];unfold m;cbn[globals set_var set_locals];exact Pu. }
exists stop;split;[exact Pt|split;[exact As|split;[lia|]]];intros a Ba Ah Ab.
assert(Mu:memory u a=memory en a)by exact(YfC4 en u lw(n2w 8)bw nw cw hp a _ Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe ltac:(change(w2n hp<=scratchStart)in Lim;exact Lim)Ba Ah Ebp).
assert(Slot:a<>(base+nw*n2w 8)%w).
{ intro Eq;apply(f_equal w2n)in Eq.
assert(Wm:w2n(nw*n2w 8)%w=w2n nw*8)by(rewrite YfC5;change(w2n(n2w 8:word 64))with 8;[reflexivity|lia]).
destruct Base as[(-> &Lt)|(Lb&Ub)].
- rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia.
- change(w2n Yy)with scratchStart in Ub;change scratchStart with 2952790016 in*.
rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia. }
assert(Mi:misses_words a(base+nw*n2w 8)%w(flatten(ValWord lg)))by(cbn;split;[exact Slot|exact I]).
destruct(YdhK _ _ _ _ Er)as(Mr&_);rewrite Mt,Mr;cbn[memory set_memory].
rewrite(YEB _ _ _ _ _ _ Mi Mm);unfold m;cbn[memory set_var set_locals];rewrite Mu;reflexivity.
Qed.
  End QGe.
Module QbBN.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QGe Qb4v QcG Qag Qb5 Qad Qae QQ QT QZ Qap.
Open Scope N_scope.
Definition YfCB:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example checked_log_registered_keys:forallb(fun key=>forallb(Qag.entry_ok key YfC9)(functions guestAst) &&Qag.keeps_key key YfC9(Yh guestFn_log_append))YfCB=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfCC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop)(ew lw bw nw cw lg hp:word 64)ret:mapped s ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->Yl s ew 88=panSem.Word lw ->Yl s lw 0=panSem.Word bw ->Yl s lw 8=panSem.Word nw ->Yl s lw 16=panSem.Word cw ->w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 -> (forall a,watch a ->w2n a+8<=w2n hp) -> (forall a,Yerh s bs tx msg dir hp owns a \/watch a -> (w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a)) ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Reg H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run.
destruct(YfCA s t ew lw bw nw cw lg hp ret M H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Run)as(stop&P&A&Grow&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- refine(Yerj s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop M Reg H P A Grow _ Dom Byte _).
+intros key In;pose proof(proj1(forallb_forall _ _)checked_log_registered_keys key In)as OK.
apply andb_true_iff in OK as(Closed&Check).
exact(Qag.Yao key YfC9 Closed(_,s)(proj1 M)Check _ _ Run).
+intros a R;destruct(Apart a(or_introl R))as(X&Y);exact(Keep a(Yeri s bs tx msg dir hp owns a R)X Y).
- intros a W;destruct(Apart a(or_intror W))as(X&Y);exact(Keep a(Below a W)X Y).
Qed.
End QbBN.
Module QbBO.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QGd QBC Qat QaJ Qau QJ Qab Qac QU Qae QaQ Qb4v QcG Qag Qb5 Qad QQ QG QT Qap.
Open Scope N_scope.
Definition YfCD:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example checked_union_registered_keys:forallb(fun key=>forallb(Qag.entry_ok key YeGI)(functions guestAst) &&Qag.keeps_key key YeGI(Yh guestFn_htab_union_into))YfCD=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfCE {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop)(hp:word 64)regions pre dst post src rv:mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)s ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src(pre++post) ->Yaw src=Yaw dst ->List.NoDup(map Yo(pre++dst::post)) -> (forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YaB s hp dst ->Ydn s hp regions(pre++dst::post) -> (forall a,Yerh s bs tx msg dir hp owns a \/watch a ->exists b len,Yop regions(pre++post)b len/\YD b len a) ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M R Reg H A Lim S D In Width ND Fit Ready Group Cover Run.
destruct(YeGS initial s t hp regions pre dst post src rv M R S D In Width ND Fit H A Lim Ready Group Run)as(stop&arrays&P&Al&Grow&_&_&_&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M R)as Ms.
assert(Keep:forall a,Yerh s bs tx msg dir hp owns a \/watch a ->memory t a=memory s a).
{ intros a C;destruct(Cover a C)as(b&len&Seg&Word);exact(Frame b len a Seg Word). }
split.
- refine(Yerj s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop Ms Reg H P Al Grow _ Dom Byte(fun a X=>Keep a(or_introl X))).
intros key I;pose proof(proj1(forallb_forall _ _)checked_union_registered_keys key I)as OK.
apply andb_true_iff in OK as(Closed&Check).
exact(Qag.Yao key YeGI Closed(_,s)(proj1 Ms)Check _ _ Run).
- intros a W;exact(Keep a(or_intror W)).
Qed.
End QbBO.
Module QbBP.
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
Import QaG QJ QN QT Qap QQ ProtectedGlobal Qag Qf2 QdF QcK QdG Qfc Qk2 QzW Qrv QSZ Qeh Qcu SiteTracker Qaq QcI QoD QaV.
Open Scope N_scope.
Import QRp QkS QcG Q6P Q9m Qab Qac QaU.
Local Abbreviation success:= (Yh guestFn_incorporate_child_on_success).
Definition YfCF f:=bool_decide(f=strlit "log_append") ||bool_decide(f=strlit "htab_union_into").
Definition YfCG f:=bool_decide(f=strlit "incorporate_child_on_error") ||YfCF f.
Local Example success_layout_checked:Ypj(strlit "incorporate_child_on_success")=success/\ YeU(strlit "incorporate_child_on_success")=true/\YnL(strlit "incorporate_child_on_success")=true/\ ev_stores_fit(params(strlit "incorporate_child_on_success"))success=true/\ checked_frame_control Yets YfCG success=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yera bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfCH(en:state 64 F)lower:=forall q x f args p ls rt fin rv,lreach success en q x ->YJ q f args ->YfCF f=true ->QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->step call fin.
Theorem YfCI(x z:state 64 F)args p ls rt r ev lower:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YF x ev ->YH ev ->QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->let call:=set_locals ls(dec_clock x)in YfCH call lower ->evaluate(p,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Proof.
intros M Owned Room Before Ev Fr Enter en Children Run Flow Time Init.
destruct success_layout_checked as(Name&Quiet&Active&Fits&Checked).
pose proof(YF6 x _ args p ls rt(proj1 M)Enter)as Name';rewrite Name in Name';subst p.
destruct(YcD x z _ args success ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Move:forall a b:state 64 F,Yj b=Yj a ->P a ->P b).
{ intros a b E(R&W);split;[exact(YgR a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros addr A;exact(eq_trans(f_equal(fun z=>memory z addr)E)(W addr A)). }
assert(EvAt:forall q u,lreach success en q u ->YF u ev).
{ intros q u At;pose proof(proj1 active_writer_table)as Closed.
pose proof(YCw _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
exact(eq_trans(proj2(Yaf _ _ Closed success en _ _(proj1 M)Keep(Y8 _ _ _ _ At)))Ev). }
assert(Carry:forall u v,step u v ->P(Yj u) ->P(Yj v)).
{ intros u v Change At;destruct(Move(Yj u)u eq_refl At)as(R&W).
destruct(Change R)as(Post&Words);apply(Move v(Yj v)eq_refl);exact(conj Post(fun a A=>eq_trans(Words a A)(W a A))). }
apply(Move(Yj z)z eq_refl).
refine(Y2S success en P(proj1 M)Yets YfCG _ _ success Checked en z _(lr0 _ _)Run Logic.I _).
- intros q u f actual body locals sh At Here Good E t v Body.
pose proof(Y8 _ _ _ _ At)as Visit;pose proof(path_mapped success en _ _ M Visit)as Mu.
change(P(Yj(set_locals locals(dec_clock u))) ->P(Yj t)).
apply Carry. apply orb_true_iff in Good as[Error|Other].
+apply bool_decide_spec in Error;subst f.
refine(Yetx body(set_locals locals(dec_clock u))t(Some(panSem.Return v))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ Body).
exact(Yett u t(strlit "incorporate_child_on_error")actual body locals sh _ ev eq_refl Mu(EvAt q u At)Fr E Body Logic.I).
+refine(Children q u f actual body locals sh t v At Here Other E Body _).
pose proof(YaP _ _ _ _(Ybz _ _ _ _ _ _ _ _ _ Visit Here E))as T;rewrite Run,Body in T;cbn[snd]in T;lia.
- intros q Good u t o At E End;apply Carry.
destruct q;cbn[Yets]in Good;try discriminate Good.
destruct(Ykr e)as[k|]eqn:Off in Good;[|discriminate Good].
pose proof(path_mapped success en _ _ M(Y8 _ _ _ _ At))as Mu.
refine(Yetx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ E).
split.
+intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
+intros a Low;destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[reflexivity|].
refine(YEB _ _ _ _ _ _ _ Write).
rewrite(Yd9U u e k ev dst Off(EvAt _ u At)Dst).
apply(YcMo ev a(w2n k)(flatten val)Fr).
*rewrite<-LENGTH_length;exact(YeQy success en u(params(strlit "incorporate_child_on_success"))e e0 k val Fits(QzW.entry_sok x _ args success ls rt(proj1 M)Enter)At Off Val).
*left;destruct Fr;lia.
- apply(Move en(Yj en)eq_refl);exact(conj Init(fun _ _=>eq_refl)).
Qed.
End Merge.
End QbBP.
Module QbBQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb5t QbBN QbBO Qb4v QbBP QcG QaJ Qat Qau QQ QG QN QJ QY Qac Qaq SiteTracker QU QcK QZ Qap QaQ Qae QT.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Section Sites.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YfCJ(s:state 64 F)hp:=exists ew lw bw nw cw lg,Ya s(strlit "e")ew/\Ya s(strlit "log")lg/\Yl s ew 88=panSem.Word lw/\ Yl s lw 0=panSem.Word bw/\Yl s lw 8=panSem.Word nw/\Yl s lw 16=panSem.Word cw/\ w2n lw+24<dimword 64/\w2n nw<=w2n cw/\8*(2*w2n cw)+32<dimword 64/\w2n bw+8*w2n cw<dimword 64/\ (forall a,watch a ->w2n a+8<=w2n hp) /\ forall a,Yerh s bs tx msg dir hp owns a \/watch a -> (w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a).
Definition YfCK(s:state 64 F):=exists src,Ya s(strlit "src")src/\Yl s src 24=panSem.Word(n2w 0).
Definition YfCL(s:state 64 F)hp:=exists regions pre dst post src,Ya s(strlit "src")(Yo src) /\Ya s(strlit "dst")(Yo dst) /\ List.In src(pre++post) /\Yaw src=Yaw dst/\List.NoDup(map Yo(pre++dst::post)) /\ (forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ YaB s hp dst/\Ydn s hp regions(pre++dst::post) /\ forall a,Yerh s bs tx msg dir hp owns a \/watch a ->exists b len,Yop regions(pre++post)b len/\YD b len a.
Definition YfCM(en:state 64 F)lower:=forall q x f args p ls rt fin rv,lreach success en q x ->YJ q f args ->YfCF f=true ->QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reg call ->forall hp,Yn call hp ->if bool_decide(f=strlit "log_append")then YfCJ call hp else(~YfCK call ->YfCL call hp).
Local Example collection_bodies:Ypj(strlit "log_append")=Yh guestFn_log_append/\ Ypj(strlit "htab_union_into")=Yh guestFn_htab_union_into.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YfCN initial en lower:mapped initial ->reached QG.entry_call initial success en ->YfCM en lower ->YfCH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower.
Proof.
intros M R Layout q x f args p ls rt fin rv At Here Good Entry call Run Time Reg.
pose proof(Y8 _ _ _ _ At)as Visit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inside.
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Rx.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(YF6 x f args p ls rt(proj1 Mx)Entry)as Body.
destruct(proj1 Reg)as(hp&os&fs&warm&H&A&Lim&_).
pose proof(Layout q x f args p ls rt fin rv At Here Good Entry Run Time Reg hp H)as L.
unfold YfCF in Good;apply orb_true_iff in Good as[Log|Union].
- rewrite Log in L;apply bool_decide_spec in Log;subst f;rewrite(proj1 collection_bodies)in Body;subst p.
destruct L as(ew&lw&bw&nw&cw&lg&E&G&C88&C0&C8&C16&Fit&Ncap&Sfit&Bfit&Below&Apart).
exact(YfCC call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ew lw bw nw cw lg hp rv Mx Reg H A Lim E G C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run).
- apply bool_decide_spec in Union;subst f;cbn in L;rewrite(proj2 collection_bodies)in Body;subst p.
destruct(classic(YfCK call))as[(src&Name&Count)|Nonempty].
+destruct(Yeu9 call fin src rv Name Count Run)as(Mem&Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros;now rewrite Mem].
refine(Yerj call bs tx msg fence first dir hp owns fin pl rows n bo arr log buf ws floor packet bytes hp Mx Reg H _ A(conj(N.le_refl _)Lim)_ Dom Byte _).
*unfold Yn;now rewrite Gl.
*intros;now rewrite Gl.
*intros;now rewrite Mem.
+specialize(L Nonempty);destruct L as(regions&pre&dst&post&src&S&D&In&Width&ND&Fit&Ready&Group&Cover).
refine(YfCE initial call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch hp regions pre dst post src rv M _ Reg H A Lim S D In Width ND Fit Ready Group Cover Run).
exact(reached_trans _ _ _ _ _ _ R Inside).
Qed.
End Sites.
End QbBQ.
Module QbBR.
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
Import QN QT QZ QaK QaO Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QvO QQ.
Import Qgw QTw QQK Qae Qad Qaa QaQ Qbg.
Import alignment.
Import Parameters.
Definition YHI {F}(s:state 64 F) (ev l hp:word 64) (P:footprint):=exists data n cap,Yn s hp/\w2n hp<=scratchStart/\YeR s l data n cap/\ 0<cap/\n<=cap/\scratchStart<=w2n l/\w2n l+24<=w2n ev/\w2n data+8*cap<=w2n l/\ (forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)).
Theorem YfCO {F}(s z t:state 64 F)ev l hp P key e rv value:mapped s ->w2n ev<=scratchEnd ->YHI s ev l hp P ->evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->exists stop,YHI t ev l stop P/\w2n hp<=w2n stop/\(aligned 3 hp ->aligned 3 stop) /\ forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound(data&n&cap&Heap&Limit& (B&Len&K) &Pos&Size&Lower&Header&End&Sep)Run.
change scratchStart with(w2n Yy)in Limit,Lower.
assert(Fit:16*cap<dimword 64)by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia).
set(R:=fun a=>P a \/w2n ev<=w2n a).
assert(Protected:YcNj s l R).
{ apply(YdUk s l data hp n cap R M Heap Limit Fit Size B Len K).
- intros Spare a[Old|High] [Eq|Eq];try specialize(Sep a Old);apply(f_equal w2n)in Eq;first[rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt ev);lia)|rewrite Yq in Eq by(pose proof(w2n_lt ev);lia)];lia.
- intros Full Span a Side[(off&In&Eq)|(Over&Before)].
+destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);destruct Side as[Old|High];try specialize(Sep a Old);lia.
+destruct Side as[Old|High];try specialize(Sep a Old);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye9I(YN1 s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdUl s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
set(stop:=if n<?cap then hp else Yac hp(n2w(8*cap*2)))in*;injection Value as<-.
intros writer Val Write;destruct(YbT writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n<capacity/\w2n base+8*capacity<=w2n l/\w2n hp<=w2n stop<=w2n Yy).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test;[apply N.ltb_lt in Test|apply N.ltb_ge in Test];lia. }
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt l);lia);reflexivity).
exists stop;split.
- exists base,(n+1),capacity;split;[unfold Yn;rewrite(proj2(Ybr _ _ _ _ Write));exact Frontier|].
split;[unfold scratchStart;change(w2n stop<=2952790016);change(w2n Yy)with 2952790016 in*;lia|split].
+destruct New as(B' &N' &K');unfold YeR,Yl in*;split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt ev);lia);lia.
+split;[lia|split;[lia|split;[exact Lower|split;[exact Header|split;[lia|]]]]].
intros a Old;specialize(Sep a Old);unfold base,capacity;destruct(n<?cap);lia.
- split;[lia|split;[unfold stop;destruct(n<?cap);[auto|intros;apply aligned_align]|]].
intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End QbBR.
Module QbBS.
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
Import QN QT QU Qam QZ Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaA QQ Qax QbBR Qaa.
Import Parameters.
Import alignment.
Theorem YfCP {F}(s t:state 64 F)ev log l hp rv P:mapped s ->w2n ev+280<=scratchEnd ->Ya s(strlit "e")ev ->Ya s(strlit "log")log ->Yl s ev 88=panSem.Word l ->YHI s ev l hp P ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->exists stop,YHI t ev l stop P/\Yl t ev 88=panSem.Word l/\w2n hp<=w2n stop/\(aligned 3 hp ->aligned 3 stop) /\forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound E Lg List Layout Run;pose proof(proj1 M:code s=Yi)as C.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsQ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&End);apply Yqg in End;subst last.
assert(Val:eval(set_var(strlit "slot")slot(set_locals(locals s)z))(Var Local(strlit "log"))=Some(ValWord log)).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg. }
destruct(YfCO s z u ev l hp P(strlit "slot")(Var Local(strlit "log"))slot log M ltac:(lia)Layout Call Val Put)as(stop&Next&Span&Align&Keep).
exists stop;split;[exact Next|split;[|exact(conj Span(conj Align Keep))]].
change(Yl u ev 88=panSem.Word l);unfold Yl;rewrite Keep;[exact List|right;rewrite Yq by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbBS.
Module QbBT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QbBR Qaa Qap QZ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QCn QRk QaQ.
Definition merge_protected(parent:word 64)(P:footprint):footprint:=fun a=>P a \/a=(parent+n2w 88)%w.
Theorem YfCQ {F}(s:state 64 F)parent l hp(P X:footprint): (forall a,X a ->w2n parent<=w2n a) ->YH parent ->Yl s parent 88=panSem.Word l ->YHI s parent l hp P ->YjJ s parent(fun a=>P a \/X a).
Proof.
intros Extra(_&Roof&_)Slot(data&n&cap&Heap&Limit&Words&Pos&Fit&Floor&Head&End&Sep).
assert(Room:w2n parent+280<dimword 64)by(change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia).
exists l,data,n,cap;split;[exact Slot|split;[exact Words|split;[exact Floor|split;[exact Head|split;[exact Pos|split;[exact Fit|split;[exact End|]]]]]]].
intros a Own Vector;assert(Band:(w2n a+8<=w2n hp/\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)) \/w2n parent<=w2n a).
{ destruct Own as[A|High];[left;exact(Sep a A)|right;exact(Extra a High)]. }
destruct Vector as[(i& [<-|[<-|[<-|[]]]] & ->)|(Lo&Hi)];rewrite ?Yq in Band by lia;lia.
Qed.
End QbBT.
Module Q8q.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbBN Qb4v QbBP QcG Qat QQ QG QJ Qac Qaq SiteTracker QU QcK QZ Qap QaQ Qae QT.
Open Scope N_scope.
Import Qb4v QbAX Qbq QaG Qmt Qag QbBT QbAg QRk QPS Qaa Qav QbBQ.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf71).
Local Example YfCR:arena_check Yf72 success=true/\ forallb(fun key=>forallb(Qag.entry_ok key merge_allow)(functions guestAst) &&Qag.keeps_key key merge_allow success)YfCB=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition YfCS(xs:list(exp 64)):=match xs with[Var Local k]=>bool_decide(k=strlit "child")|_=>false end.
Local Definition YfCT(p:prog 64):=match p with|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "incorporate_child_on_success") &&negb(YfCS xs) |_=>false end.
Local Example child_arguments_checked:forallb(YaD YfCT(fun _=>true))(functions guestAst)=true/\ excludes_site YfCT(fun _=>true)QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfCU {F}(initial x:state 64 F)site args p ls rt:mapped initial ->reached QG.entry_call initial site x ->YJ site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->reached Ydt x p(set_locals ls(dec_clock x)).
Proof.
intros M R Here E.
pose proof(YaR _ _(proj1 child_arguments_checked)_ _ _ _(proj1 M)(proj2 child_arguments_checked)R)as Check.
assert(Yes:YfCS args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YfCT]in Check;destruct(YfCS args);[reflexivity|discriminate Check|reflexivity|discriminate Check]. }
assert(Args:args=[Var Local(strlit "child")]).
{ destruct args as[|e[|u tl]];try discriminate Yes;destruct e;try discriminate Yes;destruct v;try discriminate Yes;cbn[YfCS]in Yes;apply bool_decide_spec in Yes;now subst. }
subst args;exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ E)).
Qed.
Section Merge.
Context {F:Type}(s en:state 64 F)(bs tx msg dir hp parent:word 64)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Definition reads a:=Yerh en bs tx msg dir hp owns a \/watch a.
Local Definition fields(a:word 64):=a=(parent+n2w 88)%w \/a=(parent+n2w 216)%w.
Definition YfCV:=(exists l,Yl en parent 88=panSem.Word l/\QbBR.YHI en parent l hp reads) /\Yws s(fun a=>reads a \/fields a).
Theorem YfCW t child rv pl rows n bo arr log buf ws floor fence first packet bytes:mapped s ->reached Ydt s success en ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->Yn s hp ->Yn en hp ->YfCV ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->evaluate(success,en)=(Some(panSem.Return rv),t) ->YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ (forall a,watch a ->memory t a=memory en a) /\Yl t parent 216=Yl en parent 216.
Proof.
intros M R Fr Gap Ev Evc Ch Ps H((l&Field&Storage) &Union)Reg Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Roof.
change(w2n parent+280<=2965299200)in Roof.
assert(Room:w2n parent+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,fields a ->w2n parent<=w2n a).
{ intros a[->| ->];rewrite Yq by lia;lia. }
pose proof(YfCQ en parent l hp reads fields High Fr Field Storage)as Own.
pose proof Storage as(data&count&cap&_&Lim&_&_&_&_&_&_&Sep).
assert(Bound:forall a,reads a ->w2n a+8<=w2n hp)by(intros;apply Sep;assumption).
assert(Away:forall a,reads a \/fields a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a Held;assert(Off:forall i,List.In i[64;72;184;192;96] ->a<>(parent+n2w i)%w).
{ intros i I Eq;destruct Held as[Old|[F1|F2]].
- specialize(Bound a Old);rewrite Eq,Yq in Bound by(cbn in I;lia);cbn in I;lia.
- rewrite F1 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
- rewrite F2 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
split;[intros i I;apply Off;cbn in*;tauto|apply Off;cbn;tauto]. }
pose proof(Yf7Z s en t parent child hp rv(fun a=>reads a \/fields a)M R Fr Gap Ev Evc Ch Ps Lim(fun a I=>match I with or_introl A=>or_introl(Bound a A)|or_intror B=>or_intror(High a B)end) (or_intror(or_introl eq_refl))Away Own Union Run)as Keep.
destruct(proj1 Reg)as(h&os&fs&ws0&Ptr&A&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yf73 success en t hp _(proj1 YfCR)Me H A Lim Run Logic.I)as(top&End&Al&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact(conj(fun a W=>Keep a(or_introl(or_intror W)))(Keep _(or_intror(or_intror eq_refl))))].
refine(Yerj en bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes top Me Reg H End Al Grow _ Dom Byte(fun a X=>Keep a(or_introl(or_introl X)))).
intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YfCR)key I)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qag.Yao key merge_allow Closed(_,en)(proj1 Me)Check _ _ Run).
Qed.
End Merge.
End Q8q.
Module QbBU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcG Qat QQ QJ SiteTracker QU QcK QZ Qap Qad QaQ Qae QT.
Open Scope N_scope.
Import lemmas.
Import QbBR Qgw Qil QbBS QbAY QRk Q2I.
Lemma YfCX {F}(s:state 64 F)parent cursor:scratchStart<=w2n cursor ->Yhy s parent cursor ->Y4o s parent(w2n cursor+1).
Proof.
intros Low(l&data&Start&Span&End&Slot&D&N&C).
exists l,data,0,4;refine(conj Slot(conj(conj D(conj N C))_));repeat split;lia.
Qed.
Lemma YfCY {F}(s:state 64 F)parent l data count cap hp(P:word 64->Prop):Yn s hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->YeR s l data count cap ->0<cap ->count<=cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->YHI s parent l hp P.
Proof.
intros H High Below Vec Pos Size Low Span End.
exists data,count,cap;refine(conj H(conj High(conj Vec(conj Pos(conj Size _))))).
split;[lia|split;[exact End|split;[exact Span|]]];intros a W;specialize(Below a W);split;[exact Below|left;lia].
Qed.
Theorem YfCZ {F}(s t:state 64 F)parent l data count cap hp entry rv:mapped s ->YH parent ->Yn s hp ->w2n hp<=scratchStart ->Yl s parent 88=panSem.Word l ->YeR s l data count cap ->count<cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Yl t data(count*8)=panSem.Word entry/\Y4o t parent(w2n data).
Proof.
intros M Fr H Lim Field Vec Fit Low Span End E L Run.
pose proof(proj1(proj2 Fr))as Roof.
assert(Store:YHI s parent l hp(fun _=>False)).
{ exact(YfCY s parent l data count cap hp _ H Lim(fun _ Abs=>False_rect _ Abs)Vec ltac:(lia)ltac:(lia)Low Span End). }
destruct(YfCP s t parent entry l hp rv _ M Roof E L Field Store Run)as(top&_&Field' &_).
change scratchEnd with 2965299200 in Roof.
destruct(Yf77 s t parent entry l data hp count cap rv M H Lim ltac:(change(w2n Yy)with scratchStart;lia)ltac:(lia)ltac:(lia)Span ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)E L Field Vec Run)as(Next&Size&Bounds&Cell&_).
assert(Spare:(count<?cap)=true)by(now apply N.ltb_lt).
rewrite Spare in Next,Size,Bounds,Cell;split;[exact Cell|].
exists l,data,(count+1),cap;refine(conj Field'(conj Next _));repeat split;lia.
Qed.
End QbBU.
Module QbBV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbY Qaq Qe0 QN SiteTracker QJ QS9.
Open Scope N_scope.
Import extra.
Import QagH Qad QT Qax QeS.
Lemma YfCa {F}(s caller:state 64 F)key actual tail site args:code s=Yi ->lreach(YdSG key 32(Seq(YdSH actual)tail))s site caller ->YJ site(strlit "build_mpt_indexed")args ->~In args(allcalls(strlit "build_mpt_indexed")tail) ->memory caller=memory s.
Proof.
intros C Path Here Absent.
destruct(YmD _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)]; [destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(Yo1 s _ _ _ _ _ _ _ _ _ C Yey Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(Ygi _ _ _ _ _ _ Right Here)as Bad;exact(False_rect _(Absent Bad)).
Qed.
Theorem YfCb {F}(s caller:state 64 F)site args:code s=Yi ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 0 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1 final_execution_builder_shapes)in Path.
eapply YfCa;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[Eq|[]]];discriminate Eq.
Qed.
Theorem YfCc {F}(s caller:state 64 F)site args:code s=Yi ->lreach YdSF s site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 1 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1(proj2 final_execution_builder_shapes))in Path.
eapply YfCa;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[]];discriminate Eq.
Qed.
End QbBV.
Module QbBW.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagH QagR QbY QS9 QTl QaQ Qae Qaf QN QT QJ SiteTracker Qaq Qad Qe0 QG Qb6 Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbBV Qda QagI.
Theorem YfCd input ctxt s0 k s site caller args hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start tx_root_allocation s ->lreach tx_root_allocation s site caller ->YJ site(strlit "build_mpt_indexed")args -> (Some args=List.nth_error Y5k 0 \/Some args=List.nth_error Y5k 1) ->Yn s hp ->w2n hp<=w2n Yy -> (forall a,cells frame a ->w2n YG<=w2n a/\Y2w start a/\w2n a+8<=w2n hp) -> (Some args=List.nth_error Y5k 1 ->forall u ls,let actual:=[loc "txs";loc "ntx";loc "txroot"]in lreach tx_root_allocation s(YdSH actual)u ->QJ.entry_call u(strlit "build_mpt_indexed")actual(Yh guestFn_build_mpt_indexed)ls One ->YdQR start(set_locals ls(dec_clock u))) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites At Trail Here[First|Second]H Cap Cells Inputs Held.
- rewrite(YfCb s caller site args(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Trail Here First);exact Held.
- pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
pose proof(proj1 final_execution_builder_shapes)as Shape;rewrite Shape in Trail.
destruct(YdSL s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdSF hp frame C Trail Here ltac:(injection Second as ->;cbn;intros[Eq|[]];discriminate Eq)H Cap Held)as(z&Step&Rest&Fz&_).
{ intros u z Visit Out Mark Room Limit Fu Run.
rewrite<-Shape in Visit;pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Visit))as Call.
apply(YdSc input ctxt s0 k u z(loc "txs")(loc "ntx")(strlit "txroot")hp(Yac hp(n2w 32))frame D Sites Call).
- intros ls Enter;exact(Inputs Second u ls Visit Enter).
- exact Out.
- exact Mark.
- pose proof(w2n_lt(Yac hp(n2w 32)));lia.
- intros a Own;destruct(Cells a Own)as(Front&Key&Old);repeat first[assumption|split|left;lia|lia].
- exact Fu.
- exact Run. }
rewrite(YfCc z caller site args(Ydb _ _ _ _ C Step)Rest Here Second);exact Fz.
Qed.
End QbBW.
Module QbBX.
Import SiteTracker.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaM QJ QN Qab QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbY.
Definition YfCe(f:mlstring):=existsb(fun k=>bool_decide(f=k))(List.map strlit["process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"compute_state_root"]).
End QbBX.
Module QbBY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QafC Qaf Qaq QG SiteTracker QJ QN QT QeS.
Open Scope N_scope.
Import Qe0 Qis QS9 QbY.
Local Transparent Yi.
Local Opaque guestAst.
Import Qahq QahE QahC QahD Qb6 QTl Qaf.
Import SourceSemantics.
Import panProps.
Definition YfCf:list(exp 64) := [Var Local(strlit "txs");Var Local(strlit "ntx");Var Local(strlit "txroot")].
Definition YfCg(args:list(exp 64)) :=args=YfCf.
Local Lemma YfCh {F}(start caller:state 64 F)site:code start=Yi ->reached QG.entry_call start site caller ->YJ site(strlit "build_mpt_indexed")YfCf ->exists block,reached QG.entry_call start Yjs block/\lreach Yjs block site caller.
Proof.
intros C Path Here.
destruct(YOu _ _ _ _ Path)as[Local|(p&initial&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Ygi _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Ygi _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdPG(functions guestAst)name params pc r(strlit "build_mpt_indexed")YfCf DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0060.QS9.lists_checked)in M.
destruct ProofBatch0060.QS9.declarations as(B&S);destruct ProofBatch0060.QS9.lists_checked as(_&BA&_).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=Yjs)by(unfold Yjs;congruence);subst pc;eauto.
Qed.
Theorem YfCi input ctxt s0 k site caller ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->YdYF YfCg start ->reached QG.entry_call start site caller ->YJ site(strlit "build_mpt_indexed")YfCf ->QJ.entry_call caller(strlit "build_mpt_indexed")YfCf(Yh guestFn_build_mpt_indexed)ls One ->YdQR start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values At Here Enter.
pose proof(evaluate_decls_functions _ guestAst s0 D)as C0.
destruct(YfCh start caller site C0 At Here)as(block&En&Path).
destruct(YdVr input ctxt s0 k block site caller YfCf D Sites En Path Here)as(source&rows&tx&rc&n&top&_&Tail&Tx&Rc&N&Order&_&Bound&Left&Right&Fit&Hp).
pose proof(YN _ start C0 _ _ At)as C.
destruct(YdW4 rows caller site YfCf top C Tail Here Hp Fit)as(mark&Mark&High&Cap).
assert(Room:w2n tx+16*n<=w2n mark)by lia.
pose proof(Values block site caller(strlit "txs")(strlit "txroot")tx n mark En Path(or_introl(conj eq_refl eq_refl))eq_refl Here Tx N Bound Mark Room)as V.
pose proof Enter as(vs&Args&Lookup&Tick).
destruct(ProofBatch0061.QahE.YdW5(eval caller) (Var Local(strlit "txs"))(Var Local(strlit "ntx"))(Var Local(strlit "txroot"))_ _ _ Tx N Args)as(out&A).
destruct(Yo1 caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_& ->).
exists mark,tx,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y7Q;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]].
Qed.
End QbBY.
Module QYl.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbY QTl QaQ Qae QN QT QJ SiteTracker Qaq QU QeS Qe0 QG Qb6 QQ Qaw Qah Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qdc QaM QnG Qb9 Qv2 QXn QWo QQw QV5.
Local Lemma YfCj input ctxt s0 k block caller site args tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->Ya caller(strlit "txs")tx ->w2n YG<=w2n tx/\Y2w start tx.
Proof.
intros D start Sites Block Path Here Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YdSE _ _ _ _ block caller _ _ receipt_binding_before_builders Path Here)as(u&At&To).
destruct(Ycpd start u M Base Sites(reached_trans _ _ _ _ _ _ Block At))as(bo&arr&w&hp& (init&Seen&Heap) &A&_&_&_&_&Gap&_).
pose proof(YjI(strlit "txs")YuL u site caller eq_refl To)as Same.
unfold Ya in Tx,A;rewrite Same,A in Tx;injection Tx as<-.
destruct(YdJ8 start init Yaq M Base eq_refl Seen)as(ptr&H&Low&_).
unfold Yn in Heap;rewrite Heap in H;injection H as<-.
pose proof(YdVo input ctxt s0 k init bo D M Seen Heap)as Keys.
split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Definition YfCk tx rc mark n:=YbCM(YdS7 tx mark n)(YdS7 rc mark n).
End QYl.
Module QbBZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaQ QbY Qfc QU8 Qxb Qdc.
Definition YfCl(f:mlstring):=existsb(fun k=>bool_decide(f=k)) (map strlit["lst_push";"clear_account_preserving_balance";"incorporate_tx_into_block"]).
Definition YfCm(p:prog 64):=match p with|Store(Var Local x)_=>bool_decide(x=strlit "slot") ||bool_decide(x=strlit "rl") |Store(Op asm.Add[Var Local x;_])_=>bool_decide(x=strlit "stable_logs") ||bool_decide(x=strlit "stable_lp") |_=>false end.
Local Definition YfCn p:=YfCm p||YdWI p.
Local Definition log_calls f:=YfCl f||bool_decide(f=strlit "lst_new") ||returning_memory_reader 8 f.
Local Example receipt_suffix_checked:checked_frame_control YfCn log_calls Yu5=true.
Proof. vm_compute;reflexivity. Qed.
End QbBZ.
Module QbBa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qe0 QnG QJ SiteTracker QU QG QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOn Qav QZ QbG Qaa QaQ QbY Qak Qac Qfc QdC Qxb Qdc QdD QUB Qdk QcT Qnj Qeq QdV Qbg.
Definition YfCo mark parent:=YBi mark parent Ymx/\ excludes_site(Yiw mark parent) (fun _=>true)Yj8=true/\ mark Yj8=false.
Example array_tail_stable_origins:YfCo YdJr YdJs/\ YfCo YdJs YdJt.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfCp {F} mark parent(s u:state 64 F)q:YfCo mark parent ->code s=Yi ->reached Yj8 s q u ->mark q=true ->exists p v,reached Yj8 s p v/\ child_run p v q u/\ parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Ygm mark parent Ymx D P Yj8 s u q C Root Off At Mark)as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Import QCA.
Lemma YfCq {F} (s u:state 64 F) (low:N) :mapped s ->YkB(YlB(low))s ->reached Yj8 s YdJq u ->exists hp data,Ya u(strlit "stable_logs")hp/\ low<=w2n hp/\ w2n hp+24<=w2n data<=w2n Yy/\ Yl u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct array_tail_stable_origins as(First&Second).
destruct(YfCp _ _ _ _ _ First(proj1 M)At eq_refl)as(q&v&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdJs]in Q;apply andb_true_iff in Q as(L&R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(YfCp _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YdJs];rewrite R;reflexivity))as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdJt]in B.
apply andb_true_iff in B as(Names&_);apply andb_true_iff in Names as(K&N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YN _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as(vs&_&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;assert(Inside:reached Yj8 s(Yh guestFn_lst_new)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(Yqf YbjS Yj8 s _(Yh guestFn_lst_new)low factory_excludes_heap_primitives(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)Floor Inside eq_refl)as(hp&Heap&Old&Limit).
destruct(YdJp(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))as(cap&_& -> &Room&Ptr&_).
exists hp,(Yac hp(n2w 24));split;[apply YaS|auto].
Qed.
Theorem YfCr {F}(rows s:state 64 F)top frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached Yj8 rows Yu5 s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YHg Yu5 s(fun st=>holds frame(memory st))YdJq.
Proof.
intros M H Cap Path Cells u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(YfCq rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)as(hp&data&Ptr&Bound&Room&_).
pose proof(Ybj _ _ _(n2w 8)Ptr)as Addr.
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- unfold YdJq in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(Var Local(strlit "nl")));[|injection E as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- apply(YtE u t _(Var Local(strlit "nl"))_(w2n top)(path_mapped _ _ _ _ M Site)Addr).
+rewrite Yq by(pose proof(w2n_lt data);lia);lia.
+exact E.
+lia.
Qed.
End QbBa.
Module QbBb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qe0 QnG QJ SiteTracker QU QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav QaO QZ QbG Qbs Qaa QaQ QbY Qac Qfc Qxb Qdc QdD QVH QUB QYA Qnj Qeq QdV Qbg QbBa QUl QaW Qbd Qny QbC QbN.
Local Example stable_read_origin:YfCo YdJy YdJz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Theorem YfCs {F}(s u:state 64 F)(low:N)q v:mapped s ->YkB(YlB(low))s ->reached Yj8 s(Dec(strlit "stable_lp")One YdK1 q)u ->eval u YdK1=Some v ->exists data,v=ValWord data/\low<=w2n data<=w2n Yy.
Proof.
intros M Floor At V.
destruct(YfCp _ _ _ _ _ stable_read_origin(proj1 M)At eq_refl)as(p&x&Seen&Edge&Q).
destruct p;try discriminate Q;cbn[YdJz]in Q;apply andb_true_iff in Q as(A&B).
apply YdK0 in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached Yj8 s YdJq x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(YfCq s x low M Floor Site)as(hp&data&H&Old&Room&Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybr _ _ _ _ Write));exact H. }
pose proof(Ybj _ _ _(n2w 8)H)as Addr.
assert(Cell:Yl u hp 0=panSem.Word data).
{ unfold Yl in*;rewrite(YtE x u _(Var Local(strlit "nl"))_(w2n hp+8) (path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yq by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yq by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(YsQ u _ _ _ _ _ Pos Cell V)|lia].
Qed.
Theorem YfCt {F}(s u:state 64 F) (low:N):mapped s ->YkB(YlB(low))s ->reached Yj8 s YdK4 u ->exists dst,eval u(YdK3(strlit "stable_lp"))=Some(ValWord dst) /\low<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&_&Bad&_&Ex).
assert(Root:YfA YdJy YdTj(fun _=>true)Yj8=true)by reflexivity.
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc7 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdTl _ _ Member)as Shape;change(In(YdTl p)[YdTm])in Shape.
assert(Eq:YdTl p=YdTm)by(destruct Shape as[<-|[]];reflexivity).
destruct(YdTn _ Eq)as(rest& -> &Off).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdK1=Some ?val|- _=>destruct(YfCs s x low _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya3 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaR _ _ Ex YdTk(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YN _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdTk,_)=(None,?z) |- _=>destruct(Yc5 _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya3 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdK7 ?st _ _=>assert(Init:YdK8 st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdK8 ?st _=>destruct(YdKD st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdK9 u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaR _ _ Ex tail st YdK4 u ltac:(eapply YfE;[|exact E1];exact(YN _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
Import QbBZ.
Definition YfCu p:=match p with Store(Var Local _)_=>YfCm p|_=>false end.
Definition YfCv p:=YfCm p&&negb(YfCu p).
Local Example two_stable_stores:Ye1 YfCv Yj8=[YdJq;YdK4].
Proof. vm_compute;reflexivity. Qed.
Theorem YfCw {F}(rows s:state 64 F)top frame p:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached Yj8 rows Yu5 s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YfCv p=true ->YHg Yu5 s(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(Yc7 _ _ _ _ _(proj1 M)Site Mark)as Member.
rewrite two_stable_stores in Member;destruct Member as[<-|[<-|[]]].
- exact(YfCr rows s top frame M H Cap Path Cells u t r At E Good Held).
- destruct(YfCt rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)as(dst&Addr&Old).
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
+unfold YdK4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(panLang.Load One(YdK3(strlit "lp"))));[|injection E as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
+exact(YtE u t _ _ dst(w2n top)(path_mapped _ _ _ _ M Site)Addr Old E a ltac:(lia)).
Qed.
End QbBb.
Module QYD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QnG QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaQ QbY Qak Qxb Qdc QaM QrS QfN Qab.
Definition YfCx {F}(en:state 64 F)tx rc mark i:=forall v u,reached Yae en YuZ v ->caller_path(YvV(strlit "rc"))YyD u YuZ v ->YoT v tx mark(i+1) ->YoT v rc mark i ->YoT u tx mark(i+1) /\YoT u rc mark i.
End QYD.
Module QY6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QnG QJ SiteTracker QQ QN QT QY Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOn Qav QaQ QbY Qak Qac Qfc QdC Qdc QgI QaM Qab QJa QAU Qha QzK.
Inductive descriptor_factory:=log_list|fresh_table|transaction_environment|fresh_message.
Definition YfCy k:=match k with log_list=>strlit "lst_new"|fresh_table=>strlit "htab_new" |transaction_environment=>strlit "te_new"|fresh_message=>strlit "msg_new" end.
Definition YfCz k:=Yh(match k with log_list=>guestFn_lst_new|fresh_table=>guestFn_htab_new|transaction_environment=>guestFn_te_new|fresh_message=>guestFn_msg_new end).
Definition YfD0 f:=existsb(fun k=>bool_decide(f=YfCy k))[log_list;fresh_table;transaction_environment;fresh_message].
Local Definition YfD1(p:prog 64):=match p with DecCall k One f[Const _]_=>bool_decide(f=strlit "alloc") &&existsb(fun x=>bool_decide(k=x))(map strlit["l";"t";"te";"m"])|_=>false end.
Local Example factory_floor_check:forallb(YaD YfD1 Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example factory_entries:forall k,YfD1(YfCz k)=true/\ exists ps,FLOOKUP Yi(YfCy k)=Some(ps,(YfCz k,One)).
Proof. destruct k;split;first[reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem YfD2 {F}(rows s:state 64 F)root top frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached Yj8 rows root s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->Yyp root s(fun st=>holds frame(memory st))YfD0.
Proof.
intros M H Cap Path Cells f vs p ls rt Factory Look u z v At Run Before.
apply existsb_exists in Factory as(k&_&Eq);apply bool_decide_spec in Eq;subst f.
destruct(factory_entries k)as(Mark&ps&Fn).
assert(Eq:p=YfCz k)by(eapply(Yal rows _ _ _ _ _ _ _ _(proj1 M)Fn);rewrite(proj1 M);exact Look);subst p.
pose proof(reached_trans _ _ _ _ _ _ Path At)as To.
destruct(Yqf YfD1 Yj8 rows u(YfCz k) (w2n top)factory_floor_check(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To Mark)as(hp&Heap&Old&Limit).
pose proof(path_mapped _ _ _ _ M To)as Mu.
apply(holds_local frame(memory u)(memory z));[|exact Before];intros a Own;specialize(Cells a Own).
destruct k;cbn[YfCz]in Run.
- exact(YdJn u z hp _ a Mu Heap Limit ltac:(lia)Run).
- exact(YbkA u z hp _ a Mu Heap Limit ltac:(lia)Run).
- destruct(new_environment_heap_prefix u z v(proj1 Mu)Run)as(ptr&P&_&Keep).
unfold Yn in P,Heap;rewrite Heap in P;injection P as<-;apply Keep;[change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
- destruct(Ybwl u z v(proj1 Mu)Run)as(ptr&P&_&Keep).
unfold Yn in P,Heap;rewrite Heap in P;injection P as<-;apply Keep;[change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
Qed.
End QY6.
Module QYE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaK Qam QgG Qag Qaa QaQ QbY Qak Qfc QU8 Qdc QgI QaM Qab.
Definition YfD3(p:prog 64):=match p with|Store(Op asm.Add[Var Global k;Const off])(Op _ _)=>bool_decide(k=strlit "bo") && (w2n off<=?80) |_=>false end.
Definition YfD4 f:=existsb(fun k=>bool_decide(f=k))(map strlit["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"create_ether";"get_account";"htab_new";"htab_set";
"increment_nonce";"keccak256";"lst_new";"memcpy";"msg_new";"process_message_call";"recover_sender_with_chain_id";
"set_account_balance";"te_new";"udiv_small5";"validate_transaction"]).
Local Definition middle_calls f:=if YfD4 f then true else returning_memory_reader 8 f.
Lemma YfD5 p:YfD3 p=true ->exists off op xs,p=Store(Op asm.Add[Var Global(strlit "bo");Const off])(Op op xs) /\w2n off<=80.
Proof.
destruct p;try discriminate;unfold YfD3;repeat match goal with| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K&N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto 8.
Qed.
Lemma YfD6 {F}(en:state 64 F)bo frame p:code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) -> (forall a,cells frame a ->w2n bo+88<=w2n a) ->YfD3 p=true ->YHg Yae en(fun st=>holds frame(memory st))p.
Proof.
intros C Bo Cells Mark;destruct(YfD5 p Mark)as(off&op&xs& -> &Bound).
intros s t r At E Good Held.
pose proof(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite<-(n2w_w2n off);apply YdQ;rewrite K;exact Bo. }
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity. }
destruct(Yyk s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbT _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n off),Yq in Eq by(pose proof(w2n_lt a);lia);lia.
Qed.
End QYE.
Module Q1k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qe0 QJ SiteTracker QG QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qam QbG QaQ QbY Qak Qxb Qdc QgI QaM Qab QY6 QTU Qagm QaW QcT Qdk QvO Qagl.
Definition YfD7 mark parent:=YBi mark parent Ymx/\ excludes_site(Yiw mark parent)(fun _=>true)Yu5=true/\mark Yu5=false.
Lemma YfD8 {F} mark parent(s u:state 64 F)q:YfD7 mark parent ->code s=Yi ->reached Yu5 s q u ->mark q=true ->exists p v,reached Yu5 s p v/\child_run p v q u/\parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Ygm mark parent Ymx D P Yu5 s u q C Root Off At Mark)as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Example suffix_push_origins:forall stable,YfD7(YdU3 stable)(YdU4 stable) /\ YfD7(YdU4 stable)YdU5/\ map YdU6(Ye1(YjT(YdU4 stable))Yu5)= [YdU7 stable;YdU7 stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YfD9 {F}(s:state 64 F)frame:=forall stable tail u l,reached Yu5 s(DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)tail)u ->eval u(Ybc(strlit "bo")(YUs stable))=Some(ValWord l) ->YcNj u l(cells frame).
Theorem YfDA {F}stable(s u:state 64 F)frame dst:code s=Yi ->YfD9 s frame ->reached Yu5 s(YdU2 stable)u ->eval u(Var Local(YKE stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(suffix_push_origins stable)as(First&Second&Shapes).
assert(Mark:YdU3 stable(YdU2 stable)=true)by(destruct stable;reflexivity).
destruct(YfD8 _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdU4]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdU4 stable(Seq(YdU2 stable)q2)=true)by(cbn[YdU4];rewrite Mark,R;reflexivity).
destruct(YfD8 _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdU5]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YN _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>pose proof(Yc7(YjT(YdU4 stable))_ _ _ cmd C Prev SeqMark)as Mem;pose proof(in_map YdU6 _ _ Mem)as Sig;rewrite Shapes in Sig;assert(Eq:YdU6 cmd=YdU7 stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdUA stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
Import QAc QhI QbX.
Example suffix_payload_sites:YfD7(YdTq receipt_log_pointer)(YdTr receipt_log_pointer) /\ forallb(YaD(YdTr receipt_log_pointer)YzD)(functions guestAst)=true/\ checked_spine(YdTr receipt_log_pointer)YzD Yu5=true/\ shape_spine(YdTr receipt_log_pointer)(YdTo receipt_log_pointer)(YdTs receipt_log_pointer)false Yu5=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfDB {F}(s u:state 64 F)a e v:code s=Yi ->reached Yu5 s(Store a e)u ->YdTq receipt_log_pointer(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct suffix_payload_sites as(Origin&Closed&Check&Shape).
destruct(YfD8 _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YX0 _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdTi _ _ _ _ _ _ _ _(YdTt receipt_log_pointer)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdTr]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
cbn[YdTq]in Mark.
repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
cbn[YdTo]in Var;destruct(YfI raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End Q1k.
Module QZo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qe0 QnG QJ Qaq SiteTracker QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaQ QbY Qfc QU8 Qxb Qdc QgI QaM Qab QdG QY6 QK1.
Import Q1k QTU Qagm QaW QbBZ QbBb QcI Qdd.
Definition YfDC f:=YfCl f&&negb(bool_decide(f=strlit "lst_push")).
Local Example actual_push_signatures:map YdU6(collect_sites YdU8 Yu5)= [YdU7 false;YdU7 true].
Proof. reflexivity. Qed.
Local Example actual_slot_stores:collect_sites YfCu Yu5=[YdU2 false;YdU2 true].
Proof. reflexivity. Qed.
Local Lemma YfDD {F}(s:state 64 F)frame stable:code s=Yi ->YfD9 s frame ->YHg Yu5 s(fun st=>holds frame(memory st))(YdU2 stable).
Proof.
intros C Slots u z r At E Good Held.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own.
unfold YdU2 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u(Var Local(YKE stable)))as[[[dst]| | ]|]eqn:A;try solve[injection E as _<-;reflexivity].
destruct(eval u(YdU1 stable))as[val|]eqn:V;[|injection E as _<-;reflexivity].
assert(Scalar:exists w,val=ValWord w).
{ destruct stable;[exact(YfDB s u _ _ val C At eq_refl V)|exact(YgT _ _ _ V)]. }
destruct Scalar as[w ->].
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection E as _<-;[|reflexivity].
refine(YEB _ _ _ _ _ _ _ W);split;[exact(YfDA stable s u frame dst C Slots At A a Own)|exact Logic.I].
Qed.
Local Lemma YfDE {F}(s:state 64 F)frame:code s=Yi ->YfD9 s frame ->YlE Yu5 s(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "lst_push")).
Proof.
intros C Slots site u f args pc ls rt At Here Allowed Enter z rv Run Held;apply bool_decide_spec in Allowed;subst f.
assert(Push:YdU8 site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ At Push)as Member.
pose proof(in_map YdU6 _ _ Member)as Sig;rewrite actual_push_signatures in Sig.
assert(Bind:exists stable tail,site=DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdUB;symmetry;exact E. }
destruct Bind as(stable&tail& ->);destruct Here as(_& <-).
destruct(YdUA stable u pc ls rt(Ydb _ _ _ _ C At)Enter)as(l&Operand& -> &State).
rewrite State in Run;destruct(Slots stable tail u l(Y8 _ _ _ _ At)Operand z rv Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YfDF {F}(rows s t:state 64 F)top ret frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached Yj8 rows Yu5 s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YfD9 s frame ->YlE Yu5 s(fun st=>holds frame(memory st))YfDC ->holds frame(memory s) ->evaluate(Yu5,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M H Cap Path Cells Slots Writers Held Run;pose proof(YN _ _(proj1 M)_ _ Path)as C.
refine(Y2S Yu5 s(fun st=>holds frame(memory st))C QbBZ.YfCn QbBZ.log_calls _ _ Yu5 QbBZ.receipt_suffix_checked s t _(lr0 _ _)Run Logic.I Held).
- intros site u f args pc ls rt At Here Allowed Enter;unfold QbBZ.log_calls in Allowed.
apply Bool.orb_true_iff in Allowed as[Both|Reader].
+apply Bool.orb_true_iff in Both as[W|New].
*destruct(bool_decide(f=strlit "lst_push"))eqn:Push.
-- exact(YfDE s frame C Slots site u f args pc ls rt At Here Push Enter).
-- apply(Writers site u f args pc ls rt At Here);[unfold YfDC;rewrite W,Push;reflexivity|exact Enter].
*apply bool_decide_spec in New;subst f.
exact(Ydrw _ _ _ _ _ _ _ _ _ _ _ C(YfD2 rows s _ top frame M H Cap Path Cells)At Here eq_refl Enter).
+exact(Ydrw _ _ _ _ _ _ _ _ _ _ _ C(YdWK _ _ frame 8 C)At Here Reader Enter).
- intros p Check;apply Bool.orb_true_iff in Check as[Log|Prim];[|apply Ydrv;exact(YdWJ _ _ frame p Prim)].
destruct(YfCu p)eqn:Push.
+intros u z r At;pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ At Push)as Member;rewrite actual_slot_stores in Member.
destruct Member as[<-|[<-|[]]];eapply YfDD;[exact C|exact Slots|exact(Y8 _ _ _ _ At)|exact C|exact Slots|exact(Y8 _ _ _ _ At)].
+apply Ydrv;apply(YfCw rows s top frame p M H Cap Path Cells);unfold YfCv;rewrite Log,Push;reflexivity.
Qed.
End QZo.
Module Q0E.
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
Import Qe0 QnG QJ SiteTracker QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QOn Qam Qaa QaQ QbY Qak Qac QdC Qxb QYl Qdc QgI QXK QaM Qab QdG QYD QY6 QXt.
Import Q1k QZo QTU Qxp QQK Qgw.
Definition YfDG {F}(s:state 64 F)(top l:word 64):=exists data count cap,YeR s l data count cap/\count<=cap/\w2n top<=w2n l/\w2n l+24<=w2n Yy/\ w2n top<=w2n data/\w2n data+8*cap<=w2n Yy.
Definition YfDH {F}(s:state 64 F)top:=forall stable tail u l,reached Yu5 s(DecCall(YKE stable)One(strlit "lst_push")(Y37 stable)tail)u ->eval u(Ybc(strlit "bo")(YUs stable))=Some(ValWord l) ->YfDG u top l.
Theorem YfDI {F}(rows s:state 64 F)top frame:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached Yj8 rows Yu5 s -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YfDH s top ->YfD9 s frame.
Proof.
intros M H Cap Path Cells Layout stable tail u l Site Operand.
destruct(Layout stable tail u l Site Operand)as(data&n&cap& (Base&Count&Capacity) &Size&Header&HeaderEnd&Data&End).
pose proof(reached_trans _ _ _ _ _ _ Path Site)as To.
destruct(Yqf YdU5 Yj8 rows u _(w2n top)push_excludes_heap_writers(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To eq_refl)as(hp&Heap&Old&Limit).
change(w2n Yy)with 2952790016 in*.
assert(Fit:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(YdUk u l data hp n cap _(path_mapped _ _ _ _ M To)Heap Limit Fit Size Base Count Capacity _ _).
- intros Spare a Own[->| ->];specialize(Cells _ Own).
+rewrite Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite word_mul_n2w,Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a Own[(off&In& ->)|(High&_)];specialize(Cells _ Own);[|lia].
destruct In as[<-|[<-|[<-|[]]]];rewrite Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YfDJ {F}(en:state 64 F)tx rc mark top i:=forall s,reached Yae en Yu5 s ->YfDH s top/\YlE Yu5 s(fun st=>holds(YfCk tx rc mark(i+1))(memory st))YfDC.
Theorem YfDK {F}(rows en:state 64 F)tx rc mark top n i:mapped rows ->Yn rows top ->w2n top<=w2n mark<=w2n Yy ->reached Yj8 rows Yae en ->w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->i<n ->YfCx en tx rc mark i ->YfDJ en tx rc mark top i ->YdXl en tx rc mark i.
Proof.
intros M H Cap Path Left Right I Middle Effects;split;[exact Middle|].
intros s t ret Visit Run Pair;destruct(Effects s Visit)as(Layout&Writers).
set(frame:=YfCk tx rc mark(i+1)).
assert(T:=fun a C=>YdXY tx mark(i+1)a C ltac:(lia)).
assert(R:=fun a C=>YdXY rc mark(i+1)a C ltac:(lia)).
assert(Cells:forall a,cells frame a ->w2n a+8<=w2n top)by(intros a[A|A];[destruct(T a A)|destruct(R a A)];lia).
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as To.
enough(Final:holds frame(memory t))by exact(proj2 Final).
apply(YfDF rows s t top ret frame M H ltac:(lia)To Cells(YfDI rows s top frame M H ltac:(lia)To Cells Layout)Writers);[|exact Run].
split;[intros a A B;destruct(T a A);destruct(R a B);lia|exact Pair].
Qed.
End Q0E.
Module QbBc.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qam QQ QbN QaX QG Qae Qad.
Import SourceSemantics.
Import Qac QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qac QhI QaA QbY QhY Qab Qat QfS.
Import Qas Qcy Qb6 Qa9 QeP Qi5 QiE QjQ QahX Qaha QaYF QbX QOn Qqw QPJ QnG Qaa QaQ QII QaM Qam QaX QbN QeT Qax Qae Qbg.
Local Definition way {F}(last:state 64 F):=(caller_path YK1 YlK last).
Lemma YfDL {F} k key args q(s last:state 64 F)bo limit fields:mapped s ->YpS s bo limit fields ->way last(DecCall key One(YPt k)args q)s ->exists pc ls rt v z,QJ.entry_call s(YPt k)args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord v)),z) /\ let bound:=set_var key(ValWord v)(set_locals(locals s)z)in mapped bound/\YpS bound bo limit fields/\way last q bound.
Proof.
intros M Live Path;inversion Path;subst.
match goal with Shape:shape_of ?v=One|- _=>destruct(YfI v Shape)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|]].
lazymatch goal with Ent:QJ.entry_call s _ args ?pc ?ls ?rt,E:evaluate(?pc,?en)=(Some(panSem.Return ?rv),?fin) |- _=>split;[exact(YI _ en fin _ E M)|split;[exact(Ycw4 k s fin args pc ls rt rv bo limit fields M Live Ent E)|eassumption]]end.
Qed.
Lemma YfDM {F} q(s last:state 64 F)bo limit fields name off value:mapped s ->YpS s bo limit fields ->Ya s name value ->off+8<=88 -> (forall j v,List.In(j,v)fields ->j<>off) ->YK1(Ycw8 name off q)=false ->way last(Ycw8 name off q)s ->exists next,mapped next/\YpS next bo limit((off,value)::fields) /\way last q next.
Proof.
intros M Live NameWord Bound Apart Off Path;unfold Ycw8 in Path;inversion Path;subst;try congruence.
lazymatch goal with E:evaluate(Store _ _,_)=(None,?mid) |- _=>destruct(Ycw5 s mid bo limit fields off(Var Local name)value Live NameWord ltac:(lia)Apart E)as((B&L&Floor&Kept) &Slot);exists mid;split;[exact(YI _ s mid None E M)|split;[|assumption]]end.
split;[exact B|split;[exact L|split;[exact Floor|]]];intros j x[Eq|Old];[injection Eq as<- <-;exact(conj Bound Slot)|exact(Kept j x Old)].
Qed.
Lemma YfDN {F}(s z:state 64 F)key args pc ls rt value bytes bo limit fields:mapped s ->YpS s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->QJ.entry_call s(strlit "alloc")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),z) ->let bound:=set_var key(ValWord value)(set_locals(locals s)z)in YpS bound bo limit fields ->limit<=w2n value/\YpS bound bo(w2n value+w2n bytes)fields.
Proof.
intros M Live A(vs&V&L&_)E bound Kept;rewrite A in V;injection V as<-.
unfold lookup_code in L;rewrite(proj1 M),Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>destruct(Yd8 en z bytes(ValWord value)(proj1 M)eq_refl E)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
destruct Live as(_&Base& (h&Old&Low&Cap) &_);change(Yn s value)in H;unfold Yn in H;rewrite H in Old;injection Old as<-.
specialize(Grow Cap);destruct Kept as(B&_&_&Fields).
split;[exact Low|split;[exact B|split;[lia|split;[|exact Fields]]]].
exists(Yac value bytes);split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac value bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Local Lemma YfDO {F} key args q(s last:state 64 F)bo limit fields off:mapped s ->YpS s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YK1(Ycw8 key off q)=false ->way last(DecCall key One(strlit "lst_new")args(Ycw8 key off q))s ->exists next,mapped next/\YpS next bo limit fields/\way last q next.
Proof.
intros M L Small Apart Unmarked P.
destruct(YfDL BlockList key args _ s last bo limit fields M L P)as(pc&ls&rt&val&z&_&_&Mb&Live&Path).
destruct(YfDM q _ last bo limit fields key off val Mb Live(YaS _ _ _)Small Apart Unmarked Path)as(v&Mv& (B&Bound&Floor&Entries) &Tail).
exists v;split;[exact Mv|split;[|exact Tail]];split;[exact B|split;[exact Bound|split;[exact Floor|]]];intros j x Old;apply Entries;right;exact Old.
Qed.
Local Lemma YfDP {F} key args q(s last:state 64 F)bo limit fields off bytes:mapped s ->YpS s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YK1(Ycw8 key off q)=false ->way last(DecCall key One(strlit "alloc")args(Ycw8 key off q))s ->exists next value,limit<=w2n value/\mapped next/\YpS next bo(w2n value+w2n bytes)((off,value)::fields) /\way last q next.
Proof.
intros M L Args Small Apart Unmarked P.
destruct(YfDL BlockAllocate key args _ s last bo limit fields M L P)as(pc&ls&rt&val&z&Ent&Run&Mb&Live&Path).
destruct(YfDN s z key args pc ls rt val bytes bo limit fields M L Args Ent Run Live)as(Low&New).
destruct(YfDM q _ last bo _ fields key off val Mb New(YaS _ _ _)Small Apart Unmarked Path)as(v&Mv&Lv&Tail).
exists v,val;auto.
Qed.
Local Lemma YfDQ {F}(s t:state 64 F)bo limit fields:mapped s ->YpS s bo limit fields ->way t YwC s ->YpS t bo limit fields.
Proof.
intros M L Path.
change(way t(Seq YdX4(Seq Skip YlK))s)in Path.
inversion Path;subst;try discriminate;match goal with E:evaluate(YdX4,s)=(None,?mid),R:caller_path _ _ _(Seq Skip _)_|- _=>rename E into Call;assert(Lm:YpS mid bo limit fields);[clear R Path|inversion R;subst;try discriminate;match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end;match goal with Q:caller_path _ _ _ YlK _|- _=>rewrite<-(YdXJ _ _ _ _ _ Q eq_refl);exact Lm end]end.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&mid' &_&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct L as(B&Gap&Floor&Entries);set(fr:=Yctc limit(memory s)).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdXA F en mid' bo limit fr rv(fun _ x=>x)M(conj B(conj Floor(fun a _=>eq_refl)))Run)as(Bf&H&Cells)end.
split;[exact Bf|split;[exact Gap|split;[exact H|]]];intros j x In;destruct(Entries j x In)as(Small&Dom&Slot).
split;[exact Small|split;[change(memaddrs mid' (bo+n2w j)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yl in*;change(memory mid' (bo+n2w j)%w=panSem.Word x);rewrite Cells;[exact Slot|].
destruct Floor as(h&_&Fits&_);rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Local Ltac different_offsets:=intros j x;cbn;let H:=fresh in intro H;repeat match goal with K:_ \/_|- _=>destruct K|K:False|- _=>contradiction|K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.
Theorem YfDR {F}(start b:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start YlK b ->exists pub bo tx rc req n,reached QG.entry_call start YuL pub/\ Ya pub(strlit "ntx")n/\Ya b(strlit "ntx")n/\ w2n bo+88<=w2n tx/\w2n tx+w2n(YI0 n)<=w2n rc/\w2n rc+w2n(YI0 n)<=w2n req/\ YpS b bo(w2n req+128)[(56,req);(32,rc);(24,tx)].
Proof.
intros M B Sites At;destruct array_to_beacon_checked as(Route&Scan).
destruct(YeX _ _ _ _ start b Route(proj1 M)At)as(pub&Pub&Trace).
pose proof(path_mapped _ _ _ _ M Pub)as Mp.
pose proof(YtS _ _ _ _ _ pub b Route Scan(proj1 Mp)Trace)as Trail.
destruct(Yfa _ M B(Yfb _(proj1 M)Sites))as(Prior&Saved).
destruct(YdWo start pub 0 M B Prior Saved Pub(N.le_0_l _))as(bo&tx&n&hp&Ntx&Bo&Dom&Slot&Gap&Size&H&Cap&_).
assert(Fields:YpS pub bo(w2n hp)[(24,tx)]).
{ split;[exact Bo|split;[lia|split;[exists hp;split;[exact H|lia]|]]].
intros j x[Eq|[]];injection Eq as<- <-;split;[lia|exact(conj Dom Slot)]. }
assert(Args:extra.OPT_MMAP(eval pub)[YcpQ]=Some[ValWord(YI0 n)]).
{ cbn[YcpQ extra.OPT_MMAP eval Qda.loc];rewrite Ntx;change(Some[ValWord((n*n2w 16)+(n2w 16+n2w 0))%w]=Some[ValWord(YI0 n)]);unfold YI0;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YfDP(strlit "rcs")[YcpQ]Y6X pub b bo(w2n hp)_ 32(YI0 n)Mp Fields Args ltac:(lia)ltac:(different_offsets)eq_refl Trail)as(v&rc&RcLow&Mv&Fv&Pv).
destruct(YfDO(strlit "logs")_ YcwA v b bo _ _ 40 Mv Fv ltac:(lia)ltac:(different_offsets)eq_refl Pv)as(w&Mw&Fw&Pw).
destruct(YfDP(strlit "reqs")req_args YcwC w b bo _ _ 56(n2w 128)Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z&req&ReqLow&Mz&Fz&Pz).
set(next:=Seq(Store(YfP(strlit "bo")80)(Var Local(strlit "ntx")))YwC).
destruct(YfDO(strlit "rls")_ next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y&My&Fy&Py).
assert(Final:YpS b bo(w2n req+128)[(56,req);(32,rc);(24,tx)]).
{ unfold next in Py;inversion Py;subst;try discriminate.
match goal with W:evaluate(Store _ _,_)=(None,?mid) |- _=>apply(YfDQ mid b bo _ _(YI _ y mid None W My)); [apply(Ycw6 y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W)|assumption]end. }
assert(Name:Ya b(strlit "ntx")n).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "ntx")pub b Route eq_refl(proj1 Mp)Trace);exact Ntx. }
exists pub,bo,tx,rc,req,n;split;[exact Pub|split;[exact Ntx|split;[exact Name|split;[exact Gap|split;[lia|exact(conj ReqLow Final)]]]]].
Qed.
End QbBc.
Module QbBd.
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
Import QT QN QJ QbY QgG Qav QQ Qdc Qb9 Qbd QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcy Qb6 QnG QVZ QaM QaX Qdy QnE.
Definition YfDS:=spine_route Yk8 Yj8.
Example publication_loop_checked:unique_route YfDS Yk8 Yj8(Seq Yeb Yfs).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example publication_after_block_record:forallb(cut_entry YiI ProofBatch0061.QVZ.pending_publication YwV)(functions guestAst)=true/\ YfA YiI ProofBatch0061.QVZ.pending_publication YwV QG.entry_call=true/\ YfA YiI ProofBatch0061.QVZ.pending_publication YwV Yj8=false/\ forallb(YaD ProofBatch0061.QVZ.pending_publication Qdc.writer_family)(functions guestAst)=true/\ excludes_site ProofBatch0061.QVZ.pending_publication Qdc.writer_family Yup=true/\ forallb(YaD ProofBatch0061.QVZ.pending_publication YRp)(functions guestAst)=true/\excludes_site ProofBatch0061.QVZ.pending_publication YRp Yq9=true/\ ProofBatch0061.QVZ.pending_publication Yaq=false/\ProofBatch0061.QVZ.pending_publication(Seq Yq9 Ytm)=false/\ProofBatch0061.QVZ.pending_publication Yj8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qae Qad Qbw.
Theorem YfDT {F}(start initial:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(Seq Yeb Yfs)initial ->exists rows bo top,reached QG.entry_call start Yj8 rows/\reached Yj8 rows(Seq Yeb Yfs)initial/\ FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\Yn rows top/\w2n bo+88<=w2n top<=w2n Yy.
Proof.
intros M B Sites I.
destruct(YeX _ _ _ _ start initial publication_loop_checked(proj1 M)I)as(rows&R&Path).
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as[Pr Sv].
destruct(YdIy ProofBatch0061.QVZ.pending_publication Yj8 start rows 0 publication_after_block_record M B Pr Sv R(N.le_0_l _))as(bo&top&Name&Hp&Range).
exists rows,bo,top;split;[exact R|split;[exact(YdD _ _ _ _ _ Path)|exact(conj Name(conj Hp Range))]].
Qed.
End QbBd.
Module QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qam QQ QaW Qdy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac QaT QaL QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW Qac QhI QbY Qab Qat QfS.
Import Qas Qa9 QeP Qi5 QiE QjQ QaYF QbX QOn Qqw QPJ QnG QaQ QaS QaM Qam QaX QeT Qae Qbg QbBc QVZ QWy QCA QHj QG2 QTd QaO QaL.
Local Abbreviation way:=QbBc.way.
Local Example published_rows_unique:forallb(YaD ProofBatch0061.QVZ.pending_publication Y1Q)(functions guestAst)=true/\ Ye1(fun p=>negb(separated ProofBatch0061.QVZ.pending_publication Y1Q p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Local Example rows_to_beacon_checked:let route:=spine_route YK1 Yj8 in unique_route route YK1 Yj8 YlK/\spine_check route YK1 YK1 Yj8=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Local Lemma YfDU {F} key q(s b:state 64 F)bo limit fields off:mapped s ->YpS s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YK1(Ycw8 key off q)=false ->way b(DecCall key One(strlit "lst_new")YdVt(Ycw8 key off q))s ->exists next l,limit<=w2n l/\w2n l+24<=w2n(Yac l(n2w 24)) /\mapped next/\YpS next bo(w2n(Yac l(n2w 24))+128)((off,l)::fields) /\way b q next.
Proof.
intros M Live Small Apart No Path.
destruct(YfDL BlockList key YdVt _ s b bo limit fields M Live Path)as(pc&ls&rt&l&z&Ent&Run&Mb&Kept&After).
destruct(YdVz s pc ls rt(proj1 M)Ent)as(-> &Eq);rewrite Eq in Run.
destruct Live as(_&_& (h&Ptr&Low&Cap) &_).
destruct(YdJo(YdVy s)z h _(proj1 M)Ptr Cap Run)as(esz&n&Width&Count&Stop&Bound&Same&Header&_);injection Same as<-.
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Width;injection Width as<-.
change(Some(ValWord(n2w 16:word 64))=Some(ValWord n))in Count;injection Count as<-.
destruct Kept as(Name&Gap&Old&Slots).
assert(Later:YpS(set_var key(ValWord l)(set_locals(locals s)z))bo(w2n(Yac l(n2w 24))+128)fields).
{ split;[exact Name|split;[lia|split;[eexists;split;[exact Stop|exact Bound]|exact Slots]]]. }
destruct(YfDM q _ b bo _ fields key off l Mb Later(YaS _ _ _)Small Apart No After)as(next&Mn&Fn&Way).
exists next,l;split;[exact Low|split;[exact(proj1 Header)|auto]].
Qed.
Local Ltac different_offsets:=intros j x;cbn;let H:=fresh in intro H;repeat match goal with K:_ \/_|- _=>destruct K|K:False|- _=>contradiction|K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.
Theorem YfDV {F}(start rows b:state 64 F)bo top:mapped start ->reached QG.entry_call start Yj8 rows ->Yn rows top ->FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->reached QG.entry_call start YlK b ->exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs/\w2n logs+24<=w2n(Yac logs(n2w 24)) /\w2n(Yac logs(n2w 24))+128<=w2n rls/\YaJ(w2n(Yac rls(n2w 24))+128)(globals b) /\Yan b bo 40 logs/\Yan b bo 72 rls.
Proof.
intros M Rows Hp Name Range First.
destruct rows_to_beacon_checked as(Route&Scan).
destruct(YeX _ _ _ _ start b Route(proj1 M)First)as(other&Other&Path).
destruct published_rows_unique as(Closed&Static).
assert(other=rows)by(exact(YdZd _ _ Closed QG.entry_call start Yj8 other rows(proj1 M)Static eq_refl Other Rows));subst other.
pose proof(path_mapped _ _ _ _ M Rows)as Mr.
pose proof(YtS _ _ _ _ _ rows b Route Scan(proj1 Mr)Path)as Way.
destruct(YvU YK1 YlK b rows(Store(YfP(strlit "bo")32)(Var Local(strlit "rcs")))Y6X eq_refl Way)as(first&Wrote&Rest).
pose proof(proj2(Ybr _ _ _ _ Wrote))as G.
assert(Fields:YpS first bo(w2n top)[])by(split;[now rewrite G|split;[lia|split;[exists top;split;[unfold Yn;rewrite G;exact Hp|lia]|intros j x[]]]]).
destruct(YfDU(strlit "logs")YcwA first b bo _[]40(YI _ rows first None Wrote Mr)Fields ltac:(lia)ltac:(different_offsets)eq_refl Rest)as(w&logs&Low&LogHeader&Mw&Fw&Pw).
destruct(QbBc.YfDP(strlit "reqs")req_args YcwC w b bo _ _ 56(n2w 128)Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z&req&Req&Mz&Fz&Pz).
set(next:=Seq(Store(YfP(strlit "bo")80)(Var Local(strlit "ntx")))YwC).
destruct(YfDU(strlit "rls")next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y&rls&High&StableHeader&My&Fy&Py).
assert(Final:YpS b bo(w2n(Yac rls(n2w 24))+128)[(72,rls);(56,req);(40,logs)]).
{ destruct(YvU YK1 YlK b y(Store(YfP(strlit "bo")80)(Var Local(strlit "ntx")))YwC eq_refl Py)as(mid&W&PathEnd).
apply(QbBc.YfDQ mid b bo _ _(YI _ y mid None W My)).
- apply(Ycw6 y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W).
- exact PathEnd. }
destruct Final as(Owner&_&Credit&Slots).
exists logs,rls;split;[exact Owner|];split;[exact Low|split;[exact LogHeader|split;[lia|split;[exact Credit|split;[exact(proj2(Slots 40 logs ltac:(cbn;auto)))|exact(proj2(Slots 72 rls ltac:(cbn;auto)))]]]]].
Qed.
Theorem YfDW {F}(start rows b:state 64 F)bo top:mapped start ->reached QG.entry_call start Yj8 rows ->Yn rows top ->FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->reached QG.entry_call start YlK b ->exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs/\w2n top<=w2n rls/\Yan b bo 40 logs/\Yan b bo 72 rls.
Proof.
intros M Rows Hp Name R First.
destruct(YfDV start rows b bo top M Rows Hp Name R First)as(logs&rls&B&L&H&Order&Credit&LS&RS).
exists logs,rls;split;[exact B|split;[exact L|split;[lia|exact(conj LS RS)]]].
Qed.
End QbBe.
Module QbBf.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG.
Import words.
Import Qdc QbB QQ QbN QiZ QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QnG Qam QaYF QaQ.
Local Opaque guestAst Yi Ybk.
Import QahZ Qdy QaX QbN QnG QahY.
Definition YfDX:prog 64:=Store(YfP(strlit "bo")80)(Var Local(strlit "ntx")).
Definition YfDY:=Seq YfDX YdWv.
Definition YfDZ(p:prog 64):=match p with|Seq(Store(Op asm.Add[Var Global k;Const off])(Var Local n))_=>bool_decide(k=strlit "bo") &&bool_decide(off=n2w 80) &&bool_decide(n=strlit "ntx") |_=>false end.
Definition YfDa:=spine_route YfDZ YuL.
Example block_count_binding:unique_route YfDa YfDZ YuL YfDY/\ slot_route(strlit "ntx")YfDa YuL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfDb {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YfDY s ->exists n,Ya s(strlit "ntx")n.
Proof.
intros M R;destruct block_count_binding as(Route&Slot).
destruct(YeX _ _ _ _ start s Route(proj1 M)R)as(pub&P&Path).
pose proof(YN _ _(proj1 M)_ _ P)as C.
pose proof(YnB _ _ _ _ _ _ _ Route Slot C Path)as Loc.
cbn[YfDa spine_route YuL]in Path;destruct Path as(q&a& [= <-] &Edge&_).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[YcpQ]Yj8)pub Yj8 a)in Edge;inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&_);destruct(YcpS _ _ A)as(n&Ntx&_);exists n;unfold Ya;rewrite Loc;exact Ntx end.
Qed.
End QbBf.
Module QbBg.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qav.
Import words.
Import Qdc QbB QgG QQ Qav Qac QbN Qbs QiZ.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QWy QaK Qam Qag Qbg QaYF QaQ QaO.
Local Opaque guestAst Yi Ybk.
Import QahZ Qqw QbBf QahY QbX.
Definition YfDc receipt p:=forall F(start s en:state 64 F)bo low frame,mapped start ->reached QG.entry_call start p s ->reached p s Ybk en ->YdX5 s bo low frame -> (forall x,cells frame x ->w2n x+8<=low) -> (forall off,YdWp receipt<off<=80 ->~cells frame(bo+n2w off)%w) ->exists t,reached QG.entry_call start YdWv t/\reached YdWv t Ybk en/\YdX5 t bo low frame.
Lemma YfDd {F}(s t:state 64 F)bo low frame off e value:YdX5 s bo low frame ->~cells frame(bo+n2w off)%w ->eval s e=Some(ValWord value) ->evaluate(Store(YfP(strlit "bo")off)e,s)=(None,t) ->YdX5 t bo low frame.
Proof.
intros(Bo&Floor&Held)Away V Run;destruct(YbT _ _ _ _ _ _(YdQ _ _ _ _ Bo)V Run)as(_&_&Keep).
pose proof(proj2(Ybr _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]];apply(holds_local frame(memory s)(memory t));[|exact Held].
intros x X;apply Keep;intro Eq;subst x;contradiction.
Qed.
Lemma YfDe {F}(s en:state 64 F)a e q:code s=Yi ->reached(Seq(Store a e)q)s Ybk en ->exists t,evaluate(Store a e,s)=(None,t) /\child_run(Seq(Store a e)q)s q t/\reached q t Ybk en.
Proof.
intros C Path;destruct block_output_dominates_messages as(_&_&_&_&Ex&_&Mark).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(p&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
- pose proof(YaR _ _ Ex _ _ _ _ C(eq_refl:excludes_site Y5Q Qdc.writer_family(Store a e)=true)Tail);congruence.
- eauto.
Qed.
Lemma YfDf receipt:YfDc receipt YfDY.
Proof.
intros F start s en bo low frame M Root Path Ready Owned Away.
destruct(YfDb start s M Root)as(n&Ntx).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
destruct(YfDe s en _ _ _ C Path)as(t&Write&Edge&Tail).
exists t;split;[eapply reached_child;eassumption|split;[exact Tail|]].
apply(YfDd s t bo low frame 80(Var Local(strlit "ntx"))n Ready);[apply Away;destruct receipt;cbn;lia|exact Ntx|exact Write].
Qed.
Definition YfDg key off q:prog 64:=Seq(Store(YfP(strlit "bo")off)(Var Local key))q.
Lemma YfDh receipt k key args off q:YdVw(YPt k)=true ->YdWp receipt<off<=80 ->YfDc receipt q ->YfDc receipt(DecCall key One(YPt k)args(YfDg key off q)).
Proof.
intros A O Next F start s en bo low frame M Root Path(Bo&Floor&Held)Owned Away.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(block_list_cuts false)as(_&_&_&_&Ex&_).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Mark).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(p&st&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Ex _ _ _ _ _ _(proj1 Ms)H A)as No end.
pose proof(YaR _ _ Ex _ _ _ _(YfE _ _ _ _(proj1 Ms)Edge)No Tail);congruence.
- match goal with H:shape_of ?v=One|-_=>destruct(YfI v H)as[w ->]end.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st0)=(Some(panSem.Return _),_)|-_=>destruct(Yctb k _ _ _ _ _ _ _ low frame Ms H Floor Owned Held W)as(Floor' &Post);pose proof(YCw _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 Ms)H ltac:(destruct k;reflexivity))as Ok;pose proof(Yao _ _(proj1 block_output_name_checked)(pr,st0)(proj1 Ms)Ok _ _ W)as G end.
lazymatch type of Tail with reached _ ?c _ _=>set(caller:=c)in*end.
assert(Croot:reached QG.entry_call start(YfDg key off q)caller)by(eapply reached_child;[exact Root|exact Edge]).
assert(Ready:YdX5 caller bo low frame)by(split;[unfold caller;cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Post)]).
destruct(YfDe caller en _ _ _(YN _ _(proj1 M)_ _ Croot)Tail)as(t&Write&Put&Rest).
apply(Next F start t en bo low frame M(reached_child _ _ _ _ _ _ Croot Put)Rest(YfDd caller t bo low frame off(Var Local key)w Ready(Away off O)(YaS _ _ _)Write)Owned Away).
Qed.
Theorem YfDi:forall receipt,YfDc receipt(YdWt receipt).
Proof.
intros[];first[apply YfDf|apply(YfDh false BlockAllocate(strlit "reqs")_ 56);[reflexivity|cbn;lia|]];first[apply YfDf|apply(YfDh false BlockList(strlit "rls")_ 72);[reflexivity|cbn;lia|apply YfDf]].
Qed.
End QbBg.
Module QbBh.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG.
Import words.
Import Qdc QbB Qai Qad QQ QiZ Qgw Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ QaYF QaS QaQ Qaa.
Local Opaque guestAst Yi Ybk.
Import Qqw QahY QbBg.
Definition YfDj(l data:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=(l+n2w 0)%w \/a=(l+n2w 8)%w \/a=(l+n2w 16)%w;holds:=fun m=>m(l+n2w 0)%w=panSem.Word data/\m(l+n2w 8)%w=panSem.Word(n2w 0) /\m(l+n2w 16)%w=panSem.Word(n2w 16)|}.
intros m m' Same(D&N&C);repeat split;rewrite Same;auto.
Defined.
Definition YfDk receipt(bo l data:word 64):=YbCM(Yjx(bo+n2w(YdWp receipt))%w(panSem.Word l))(YfDj l data).
Lemma YfDl receipt(bo l data:word 64):w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+128<=w2n Yy -> (forall x,cells(YfDk receipt bo l data)x ->w2n x+8<=w2n data+128) /\ (forall off,YdWp receipt<off<=80 ->~cells(YfDk receipt bo l data)(bo+n2w off)%w) /\ YiR(cells(Yjx(bo+n2w(YdWp receipt))%w(panSem.Word l)))(cells(YfDj l data)).
Proof.
intros Bo Header Fit;change(w2n data+128<=2952790016)in Fit.
assert(Off:YdWp receipt<=72)by(destruct receipt;cbn;lia).
split;[|split].
- intros x[->|[->|[->| ->]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off O[E|[E|[E|E]]];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x -> [E|[E|E]];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YfDm {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybk en ->lower<=clock en ->exists t bo l data hp,reached QG.entry_call start YlK t/\reached YlK t Ybk en/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yl t bo(YdWp receipt)=panSem.Word l/\ YeR t l data 0 16/\YaJ(w2n data+128)(globals t) /\ w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp/\data=Yac l(n2w 24).
Proof.
intros M B P S Enter Time.
destruct(YdWu receipt start en lower M B P S Enter Time)as(q&u&bo&l&data&hp& -> &Root&Path&Name&Floor&Ptr&Words&Bo&Header&Room&Heap&Canonical).
destruct(YfDl receipt bo l data Bo Header ltac:(lia))as(Owned&Away&Sep).
set(frame:=YfDk receipt bo l data)in*.
assert(Ready:YdX5 u bo(w2n data+128)frame)by(exact(conj Name(conj Floor(conj Sep(conj Ptr Words))))).
destruct(YfDi receipt F start u en bo _ frame M Root Path Ready Owned Away)as(builder&At&To&Init).
destruct(YdXB start builder en bo _ frame Owned M At To Init)as(t&Seen&Rest&Global&Limit&_&Field&HeaderWords).
exists t,bo,l,data,hp;exact(conj Seen(conj Rest(conj Global(conj Field(conj HeaderWords(conj Limit(conj Bo(conj Header(conj Room(conj Heap Canonical)))))))))).
Qed.
Theorem YfDn {F} receipt(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybk en ->lower<=clock en ->exists t bo l data hp,reached QG.entry_call start YlK t/\reached YlK t Ybk en/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yl t bo(YdWp receipt)=panSem.Word l/\ YeR t l data 0 16/\YaJ(w2n data+128)(globals t) /\ w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yy/\Yn en hp.
Proof.
intros M B P S At Time.
destruct(YfDm receipt start en lower M B P S At Time)as(t&bo&l&data&hp&H).
exists t,bo,l,data,hp;tauto.
Qed.
End QbBh.
Module Q1h.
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
Import Qe0 QJ SiteTracker QU QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaK QZ Qaa QaQ QbY Qdc QgI QaM Qab QY6 Qbg.
Import Qgw QvO.
Import Q0E.
Definition YfDo {F}(s:state 64 F)(top l:word 64):=exists data n cap,YeR s l data n cap/\0<cap/\n<=cap/\w2n top<=w2n l/\ w2n l+24<=w2n data/\w2n data+8*cap<=w2n Yy.
Lemma YfDp {F}(s:state 64 F)top l:YfDo s top l ->YfDG s top l.
Proof. intros(data&n&cap&W&P&Size&Old&H&B);exists data,n,cap;split;[exact W|repeat split;lia]. Qed.
Theorem YfDq {F}(s z t:state 64 F)top l hp key e value rv:mapped s ->Yn s hp ->w2n l+24<=w2n hp<=w2n Yy ->YfDo s top l ->evaluate(Yh guestFn_lst_push,YN1 s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YfDo t top l.
Proof.
intros M H(Low&Limit)(data&n&cap&Words&Pos&Size&Floor&Head&Top)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Top;change(dimword 64)with 18446744073709551616;lia).
destruct(YdUl s z l data hp n cap rv M H Limit Fit Size Words Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
assert(Layout:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n Yy).
{ unfold base,capacity;destruct(n<?cap)eqn:Guard; [apply N.ltb_lt in Guard|apply N.ltb_ge in Guard;specialize(Span eq_refl)];repeat split;lia. }
destruct Layout as(P&N&Header&Bound);intros writer Val Write.
set(slot:=(base+n2w n*n2w 8)%w)in*.
assert(Slot:Ya writer key slot)by(apply YaS).
destruct(YbT writer t(Var Local key)e slot value Slot Val Write)as(_&_&Other).
assert(Index:w2n slot=w2n base+n*8)by(unfold slot;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yy);lia);reflexivity).
exists base,(n+1),capacity;split;[|repeat split;assumption].
destruct New as(B&Len&K);unfold YeR,Yl in*.
split;[|split];rewrite Other;try assumption.
all:intro E;apply(f_equal w2n)in E;rewrite Index,Yq in E by(pose proof(w2n_lt Yy);lia);lia.
Qed.
End Q1h.
Module Q0Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QbB QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QaL QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS.
Import Qas Qcy Qb6 Qa9 QaYF QbX Qqw QnG QaQ QaS QaM QaX Qae QbBc QHj QG2 QaL QbBe QbBh QkP Q1h QahY QTU.
Definition YfDr {F}(stable:bool)(s:state 64 F)bo top:=exists l,Yan s bo(YUs stable)l/\YaJ(w2n l+24)(globals s) /\YfDo s top l.
Theorem YfDs {F}(start rows b wrapper:state 64 F)bo top:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start Yj8 rows ->Yn rows top ->FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yy ->reached QG.entry_call start YlK b ->reached QG.entry_call start Ybk wrapper ->forall stable,YfDr stable b bo top.
Proof.
intros M B Sites Rows Hp Name Range First W stable.
destruct(YfDW start rows b bo top M Rows Hp Name Range First)as(logs&rls&Owner&L&R&LS&RS).
destruct(Yfa start M B(Yfb _(proj1 M)Sites))as[Pr Sv].
destruct(YfDn stable start wrapper 0 M B Pr Sv W(N.le_0_l _))as(first&block&l&data&limit&Fst&_&G&Ptr&Words&Credit&Old&Head&Room&_).
assert(first=b)by(exact(YeT start first b(proj1 M)Fst First));subst first.
rewrite Owner in G;injection G as<-.
assert(Order:w2n top<=w2n l/\Yan b bo(YUs stable)l).
{ destruct stable;cbn[YUs YdWp]in*.
- rewrite(proj2 RS)in Ptr;injection Ptr as<-;auto.
- rewrite(proj2 LS)in Ptr;injection Ptr as<-;auto. }
exists l;split;[exact(proj2 Order)|split].
- destruct Credit as(h&H&Rng);exists h;split;[exact H|lia].
- exists data,0,16;split;[exact Words|];repeat split;lia.
Qed.
End Q0Z.
Module Q1D.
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
Import Qe0 QJ SiteTracker QG QQ QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaO QaK Qam Qaa QaQ QbY Qdc QaS QgI QaM Qab QY6 Qbg.
Import QTU QQK QvO.
Import Q0Z Q1h QTw QcO.
Theorem YfDt {F}stable(s z t:state 64 F)bo top pc ls rt rv value:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDr stable s bo top ->QJ.entry_call s(strlit "lst_push")(Y37 stable)pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->let writer:=set_var(YKE stable)rv(set_locals(locals s)z)in eval writer(YdU1 stable)=Some(ValWord value) ->evaluate(YdU2 stable,writer)=(None,t) ->YfDr stable t bo top.
Proof.
intros M Bound Bo(l& (Dom&Ptr) & (hp&Heap&Low&Limit) &Live)Call Run writer Val Write.
destruct(YdUA stable s pc ls rt(proj1 M)Call)as(actual&Operand& -> &E);rewrite E in Run.
pose proof(YOd s _ _ _(YdQ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybc(strlit "bo")(YUs stable))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
pose proof(YfDq s z t top l hp _ _ value rv M Heap(conj Low Limit)Live Run Val Write)as New.
destruct Live as(data&n&cap& (Base&Count&Capacity) &Pos&Size&Header&Head&End).
assert(Fit:16*cap<dimword 64)by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia).
set(cell:=(bo+n2w(YUs stable))%w).
assert(Small:YUs stable+8<=88)by(destruct stable;cbn;lia).
assert(Old:w2n cell+8<=w2n top)by(unfold cell;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Protected:YcNj s l(fun a=>a=cell)).
{ apply(YdUk s l data hp n cap _ M Heap Limit Fit Size Base Count Capacity).
- intros Spare a -> [Eq|Eq];apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a -> [(off&In&Eq)|(High&_)];[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot& -> &Other).
destruct(Other cell eq_refl)as(Away&Before).
destruct(YbT writer t(Var Local(YKE stable))(YdU1 stable)slot value(YaS _ _ _)Val Write)as(_&_&Kept).
destruct(Ye9I(YN1 s l)z l hp n cap 8 _ M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Count Capacity Run)as(Hend&Gain).
exists l;split;[split|split].
- rewrite(proj1(evaluate_invariants _ _ _ _ Write));change(memaddrs z cell);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom.
- change(memory t cell=panSem.Word l);rewrite(Kept cell Away);change(memory z cell=panSem.Word l);rewrite Before;exact Ptr.
- destruct(Ybr _ _ _ _ Write)as(_&G);rewrite G;change(YaJ(w2n l+24)(globals z));eexists;split;[exact Hend|lia].
- exact New.
Qed.
End Q1D.
Module QRB.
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
Import Qam QaQ QbY Qdc QVH QgI QaM Qab QY6.
Import QTU.
Import Q0Z Q1D QaC Quu QaZ Qdd QbC.
Definition Yxs:prog 64:=DecCall(YKE false)One(strlit "lst_push")(Y37 false) (Seq(YdU2 false)YdK5).
Definition Yuf:=While(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))Yxs.
Theorem YfDu {F}(s t:state 64 F)bo top:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDr false s bo top ->evaluate(Yxs,s)=(None,t) ->YfDr false t bo top.
Proof.
intros M Bound Bo Live Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y37 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yvb _ _ _ _ Store)as(v&Val).
destruct(YgT _ _ _ Val)as[w ->].
pose proof(YfDt false s z mid bo top pc ls rt rv w M Bound Bo Live Enter Call Val Store)as After.
destruct(Yc5 _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End QRB.
Module Q1R.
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
Import Qam QZ QgG Qag QaQ QbY Qdc QgI QaM Qab QY6.
Import QTU.
Import QaL QcO QaC Quu QBk QaZ Qdd QbC QRB QNW.
Theorem YfDv {F}(s t:state 64 F)bo l(P:footprint):mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 40 l ->YEh s l P ->evaluate(Yxs,s)=(None,t) ->YEh t l P/\forall a,P a ->memory t a=memory s a.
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
pose proof(Yf8u s z mid l P(YKE false)(YdU1 false)rv w M Live Call Val Store)as After.
destruct(Yc5 _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
Theorem YfDw {F}(s t:state 64 F)bo l(P:footprint):mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YEh s l P ->evaluate(Yuf,s)=(None,t) ->YEh t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yan u bo 40 l/\YEh u l P/\forall a,P a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
refine(Ybnu I _ Yxs eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Bu&S&V&Old)E;destruct(YfDv u z bo l P Mu Bu S V E)as(New&Kept).
split;[exact(YI _ _ _ _ E Mu)|split].
+rewrite(Yao _ _(proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")Yoq Yxs=true)_ _ E);exact Bu.
+split;[split|split].
*rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
*unfold Yl;rewrite Kept by exact Cell;exact(proj2 S).
*exact New.
*intros a A;rewrite Kept by exact A;exact(Old a A).
Qed.
End Q1R.
Module Q25.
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
Import Qe0 QJ SiteTracker QQ QN QT Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ Qaa QaQ QbY Qdc QgI QaM Qab QY6.
Import Qgw.
Import Q0Z Q1h QaL QaZ QRB QNW Q1R.
Definition YfDx(bo stable:word 64):footprint:=fun a=>a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/exists off,List.In off[0;8;16] /\a=(stable+n2w off)%w.
Definition YfDy {F}(s:state 64 F)bo top:=exists raw stable,Yan s bo 40 raw/\Yan s bo 72 stable/\YfDo s top stable/\ YEh s raw(YfDx bo stable).
Theorem YfDz {F}(s t:state 64 F)bo top:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDy s bo top ->evaluate(Yuf,s)=(None,t) ->YfDy t bo top/\YfDr true t bo top.
Proof.
intros M Bo(raw&stable&L&R&Live&Sep)Run.
set(P:=YfDx bo stable)in*.
assert(A:P(bo+n2w 40)%w)by(left;reflexivity).
assert(B:P(bo+n2w 72)%w)by(right;left;reflexivity).
assert(H:forall off,List.In off[0;8;16] ->P(stable+n2w off)%w)by(intros off Mem;right;right;exists off;auto).
destruct(YfDw s t bo raw P M Bo A L Sep Run)as(New&Kept).
assert(L':Yan t bo 40 raw)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 L)|unfold Yl;rewrite(Kept _ A);exact(proj2 L)]).
assert(R':Yan t bo 72 stable)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 R)|unfold Yl;rewrite(Kept _ B);exact(proj2 R)]).
destruct Live as(data&n&cap& (Base&Count&Capacity) &Pos&Size&Old&Head&End).
assert(After:YfDo t top stable).
{ exists data,n,cap;split;[|repeat split;assumption].
unfold YeR,Yl;split;[|split];rewrite Kept by(apply H;cbn;auto);assumption. }
split;[exists raw,stable;exact(conj L'(conj R'(conj After New)))|].
exists stable;split;[exact R'|split;[|exact After]].
destruct New as(hp&buf&k&c&Heap&Words&Positive&Fits&Header& (Space&Limit) &Safe).
exists hp;split;[exact Heap|].
destruct(Safe _(H 16 ltac:(cbn;auto)))as(Last&_).
rewrite Yq in Last by(pose proof(w2n_lt data);lia);lia.
Qed.
End Q25.
Module Q3x.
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
Import Qe0 QJ SiteTracker QN QT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ QaQ QbY Qdc QaS QgI QaM Qab QY6.
Import Qgw.
Import QaZ QNW.
Lemma YfE0 {F}(s t:state 64 F)l P hp:YEh s l P ->Yn s hp ->YaJ(w2n hp)(globals t) -> (forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->YEh t l P.
Proof.
intros(old&data&n&cap&H& (B&N&C) &Pos&Size&Head&End&Sep)Heap(last&Hp&Gain&Limit)Keep.
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
exists last,data,n,cap;split;[exact Hp|split].
- unfold YeR,Yl;split;[|split];rewrite Keep by(cbn;auto);assumption.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&Disj);split;[lia|exact Disj].
Qed.
End Q3x.
Module Q2f.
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
Import Qe0 QJ SiteTracker QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbs QgG Qag QaQ QbY Qxb Qdc QgI QaM Qab QY6.
Import QUl.
Import Q0Z QaZ QbC QRB Qd0 Qav QbN.
Definition YTj(p:prog 64):=match p with|DecCall k _ f[panLang.Load One(Op asm.Add[Var Global name;Const off]);Const _]_=>bool_decide(k=strlit "slot") &&bool_decide(f=strlit "lst_push") &&bool_decide(name=strlit "bo") &&bool_decide(off=n2w 40) |_=>false end.
Definition YfE1:=match Yu5 with|Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Example raw_push_closed:forallb(YaD YTj outside_transaction)(functions guestAst)=true/\ excludes_site YTj outside_transaction YfE1=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YfE2 {F}(s u:state 64 F)q:code s=Yi ->reached Yxs s q u ->YTj q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya3 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YTj outside_transaction child=true).
{ pose proof(YaR _ _(proj1 raw_push_closed)child v q u(YfE _ _ _ _ C E)Off Next);congruence. }
unfold Yxs in E;inversion E;subst;[eapply YeI;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem YfE3 {F}(s u:state 64 F)q bo top:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDr false s bo top ->reached Yuf s q u ->YTj q=true ->YfDr false u bo top.
Proof.
intros M Bound Bo Live At Mark;remember(clock s)as fuel;revert s M Bo Live At Heqfuel.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s M Bo Live At ->.
destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Yuf in E;inversion E;subst.
- rewrite(YfE2(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(Yxs,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;refine(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M)_(YfDu(dec_clock s)z bo top M Bound Bo Live Run)Next eq_refl);rewrite(Yao _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yoq Yxs=true)_ _ Run);exact Bo end.
+exfalso;match goal with H:evaluate(Yxs,_)=(Some panSem.Continue,_) |- _=>exact(YfU Yxs eq_refl _ _ _ H)end.
Qed.
Definition YfE4:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)])) (Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq YdTk(Seq Yuf YfE1))).
Local Example raw_prefix_shape:Yu5=YfE4. Proof. reflexivity. Qed.
Local Opaque YfE1.
Theorem YfE5 {F}(s u:state 64 F)q bo top:mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfDr false s bo top ->reached Yu5 s q u ->YTj q=true ->YfDr false u bo top.
Proof.
intros M Bound Bo Live At Mark;rewrite raw_prefix_shape in At.
unfold YfE4 in At.
do 2(destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(p&st&E&Next)];[subst q;discriminate Mark|];inversion E;subst;clear E At;rename Next into At).
destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(p&st&E&Next)];[subst q;discriminate Mark|];inversion E;subst.
- exfalso;lazymatch type of Next with reached _ ?x _ _=>pose proof(YaR _ _(proj1 raw_push_closed)YdTk x q u(proj1 M)eq_refl Next);congruence end.
- lazymatch goal with W:evaluate(YdTk,_)=(None,_) |- _=>destruct(Yc5 _ _ _ _ W)as(newval&_&Eq);subst end.
destruct(Ya3 _ _ _ _ Next)as[(Eq&_)|(p&st&Edge&More)];[subst q;discriminate Mark|];inversion Edge;subst.
+lazymatch type of More with reached _ ?x _ _=>exact(YfE3 x u q bo top M Bound Bo Live More Mark)end.
+exfalso;lazymatch type of Edge with child_run ?p ?x _ ?z=>pose proof(YaR _ _(proj1 raw_push_closed)YfE1 z q u(YfE p x _ z(proj1 M)Edge) (proj2 raw_push_closed)More);congruence end.
Qed.
End Q2f.
Module Q3b.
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
Import Qe0 QJ SiteTracker QU QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaO QZ Qaa QaQ QbY QzK Qdc QaS QVH QUB QgI QaM Qab QY6 QdV Qbg.
Import QUl QYA.
Import QCA QBk QaZ QbC.
Theorem YfE6 {F}(s t:state 64 F)data:mapped s ->YdK8 s data ->evaluate(YdK7,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n data ->memory t a=memory s a.
Proof.
intros M Cursor Run.
set(P:=fun u:state 64 F=>mapped u/\YdK8 u data/\globals u=globals s/\ forall a,w2n a+8<=w2n data ->memory u a=memory s a).
assert(Init:P s)by(exact(conj M(conj Cursor(conj eq_refl(fun _ _=>eq_refl))))).
enough(Final:P t)by exact(proj2(proj2 Final)).
refine(Ybnu P _ YdK6 eq_refl _ _ s t Init Run).
- intros u I;exact I.
- intros u z(Mu&C&G&Old)E;split;[exact(YI _ _ _ _ E Mu)|split;[exact(YdKB u z data Mu C E)|]].
destruct(Ya5 _ _ _ _ E)as(mid&Put&Step);destruct(Yc5 _ _ _ _ Step)as(v&_& ->).
split;[change(globals mid=globals s);rewrite(proj2(Ybr _ _ _ _ Put));exact G|].
intros a A;change(memory mid a=memory s a);rewrite<-(Old a A).
destruct C as(i&Ptr&Ix&Bound).
refine(YtE u mid _ _(data+n2w(i*8))%w(w2n data)Mu(YdK9 u _ data i Ptr Ix)_ Put a ltac:(lia)).
rewrite Yq by exact Bound;lia.
Qed.
Import QUB QYA Qny.
Theorem YfE7 {F}(s z len zero t:state 64 F)hp ls rv read:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in evaluate(YdJq,writer)=(None,len) ->eval len YdK1=Some read ->evaluate(YdTk,set_var(strlit "stable_lp")read len)=(None,zero) ->evaluate(YdK7,zero)=(None,t) ->YaJ(w2n hp)(globals t) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Limit Run.
destruct(YdJo(set_locals ls(dec_clock s))z hp rv(proj1 M)H Limit Run)as(esz&cap&Width&Count&Stop&Span& -> &Header&Base&Eight&Sixteen).
set(data:=Yac hp(n2w 24))in*;intros writer Put Read Zero Loop.
assert(Mz:mapped z)by(exact(YI _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(YI _ _ _ _ Put Mz)).
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply Ybj;apply YaS).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite Yq by(pose proof(w2n_lt data);lia);reflexivity).
assert(Away:=YtE writer len _ _ _(w2n hp+8)Mz Addr ltac:(lia)Put).
assert(L:Ya len(strlit "stable_logs")hp)by(unfold Ya;rewrite(proj1(Ybr _ _ _ _ Put));apply YaS).
assert(B:Yl len hp 0=panSem.Word data).
{ unfold Yl;rewrite Away;[exact Base|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YsQ len _ hp 0 data read L B Read)as ->.
destruct(Yc5 _ _ _ _ Zero)as(v& [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in*.
assert(Cursor:YdK8 en data)by(exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]).
destruct(YfE6 en t data Ml Cursor Loop)as(G&Old).
split.
- rewrite G;change(YaJ(w2n hp)(globals len));rewrite(proj2(Ybr _ _ _ _ Put)).
exists(Yac data(esz*cap)%w);split;[exact Stop|lia].
- intros a A;rewrite Old by lia;change(memory len a=memory s a);rewrite Away by lia.
exact(YdJn(set_locals ls(dec_clock s))z hp _ a M H Limit A Run).
Qed.
End Q3b.
Module Q0x.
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
Import Qe0 QJ SiteTracker QG QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbs QaQ QbY Qak Qdc QaS QVH QUB QgI QaM Qab QY6.
Import QTU QUl QYA.
Import Qav.
Import Q3b Q2f Qaj QbN.
Definition Yr2(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "rl") &&bool_decide(f=strlit "lst_push") |_=>false end.
Definition YfE8:=match YfE1 with|Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ tail)))))))=>tail|_=>Skip end.
Definition YfE9:prog 64:=If(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0))) (Assign Local(strlit "stable_log_cap")(Const(n2w 1)))Skip.
Definition stable_site:=DecCall(YKE true)One(strlit "lst_push")(Y37 true)YfE8.
Definition YfEA:=Seq YdJq(Dec(strlit "stable_lp")One YdK1(Seq YdTk(Seq YdK7 stable_site))).
Definition YfEB:list(exp 64):=[Const(n2w 8);Var Local(strlit "stable_log_cap")].
Definition YfEC:=DecCall(strlit "stable_logs")One(strlit "lst_new")YfEB YfEA.
Definition YfED:=Dec(strlit "stable_log_cap")One(Var Local(strlit "nl"))(Seq YfE9 YfEC).
Local Example tail_shape:YfE1=YfED.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:forallb(YaD Yr2 outside_transaction)(functions guestAst)=true/\ excludes_site Yr2 outside_transaction YfE8=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YfE8.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=Yi ->reached stable_site s q t ->Yr2 q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya3 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site Yr2 outside_transaction child=true).
{ pose proof(YaR _ _(proj1 exclude_stable_push)child v q t(YfE _ _ _ _ C E)Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply YeI;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Local Ltac YdPB Path Edge Tail Mark:=let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(p&v&Edge&Tail)];[rewrite<-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark:=lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;let Off:=fresh in assert(Off:excludes_site Yr2 outside_transaction p=true)by reflexivity;pose proof(YaR _ _(proj1 exclude_stable_push)p s q t C Off Path);congruence end.
Theorem YfEE {F}(s u:state 64 F)q hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->reached YfE1 s q u ->Yr2 q=true ->YaJ(w2n hp)(globals u) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M H Limit At Mark;rewrite tail_shape in At;unfold YfED in At.
YdPB At E1 P1 Mark.
YdPB P1 E2 P2 Mark;[dead_stable P2(proj1 M)Mark|].
match goal with Run:evaluate(YfE9,?x)=(None,?y) |- _=>pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfE9 eq_refl x y None(proj1 M)Run)as Keep;change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;assert(My:mapped y)by(exact(YI _ _ _ _ Run M));assert(Hy:Yn y hp)by(unfold Yn;rewrite G;exact H)end.
unfold YfEC in P2;YdPB P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>assert(Off:excludes_site Yr2 outside_transaction body=true)by(eapply YeI;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);pose proof(YaR _ _(proj1 exclude_stable_push)body x q u(YfE _ _ _ _(proj1 My)E3)Off P3);congruence end.
- match goal with Ent:QJ.entry_call ?y(strlit "lst_new")_ ?body _ _|- _=>destruct Ent as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity);pose proof(Yal y _ _ _ _ _ _ _ _(proj1 My)Fn L)as ->end.
assert(C3:=YfE _ _ _ _(proj1 My)E3).
unfold YfEA in P3;YdPB P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=YfE _ _ _ _ C3 E4).
YdPB P4 E5 P5 Mark.
assert(C5:=YfE _ _ _ _ C4 E5).
YdPB P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=YfE _ _ _ _ C5 E6).
YdPB P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _(YfE _ _ _ _ C6 E7)P7 Mark).
match goal with R:evaluate(Yh guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),S:evaluate(YdJq,_)=(None,?st),V:eval ?st YdK1=Some ?read,Z:evaluate(YdTk,_)=(None,?zero),Loop:evaluate(YdK7,?zero)=(None,?last) |- _=>destruct(YfE7 y z st zero last hp ls rv read My Hy Limit R S V Z Loop)as(Credit&W);split;[exact Credit|intros a A;rewrite(W a A),Mem;reflexivity]end.
Qed.
End Q0x.
Module QbBi.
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
Import Qe0 QJ SiteTracker QN QT Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ Qaa QaQ QbY Qdc QaS QgI QaM Qab QY6.
Import Qgw.
Import Q0Z QaL QaZ QNW Q25.
Definition YfEF {F}(s:state 64 F)bo top:=YfDr false s bo top/\YfDy s bo top.
Definition YfEG(bo raw stable:word 64):footprint:=fun a=>YfDx bo stable a \/exists off,List.In off[0;8;16] /\a=(raw+n2w off)%w.
Lemma YfEH {F}(s:state 64 F)bo top raw P:Yan s bo 40 raw ->w2n top<=w2n raw ->YEh s raw P ->YfDr false s bo top.
Proof.
intros LS Old(hp&data&n&cap&Heap&Words&Pos&Size&Head&End&Sep).
exists raw;split;[exact LS|split;[exists hp;split;[exact Heap|lia]|]].
exists data,n,cap;split;[exact Words|repeat split;lia].
Qed.
Theorem YfEI {F}(s t:state 64 F)bo top hp:YfEF s bo top ->Yn s hp ->YaJ(w2n hp)(globals t) ->memaddrs t=memaddrs s -> (forall raw stable,Yan s bo 40 raw ->Yan s bo 72 stable ->forall a,YfEG bo raw stable a ->memory t a=memory s a) ->YfEF t bo top.
Proof.
intros((p&PSlot&_&d&k&c&_&_&_&Floor&_) & (raw&stable&L&R&Live& (old&data&n&cap&Heap&Words&Pos&Size&Head&End&Sep)))H(last&Hp&Gain&Limit)Domain Frame.
assert(raw=p)by(pose proof(proj2 PSlot)as A;change(Yl s bo 40=panSem.Word p)in A;rewrite(proj2 L)in A;now injection A);subst p.
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
specialize(Frame raw stable L R).
assert(B40:YfEG bo raw stable(bo+n2w 40)%w)by(left;left;reflexivity).
assert(B72:YfEG bo raw stable(bo+n2w 72)%w)by(left;right;left;reflexivity).
assert(L':Yan t bo 40 raw)by(split;[rewrite Domain;exact(proj1 L)|unfold Yl;rewrite(Frame _ B40);exact(proj2 L)]).
assert(R':Yan t bo 72 stable)by(split;[rewrite Domain;exact(proj1 R)|unfold Yl;rewrite(Frame _ B72);exact(proj2 R)]).
assert(Headers:forall l buf num capacity,(l=raw \/l=stable) ->YeR s l buf num capacity ->YeR t l buf num capacity).
{ intros l buf num capacity Which(B&N&C).
assert(Keep:forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros off Mem;apply Frame;destruct Which as[->| ->];[right|left;right;right];exists off;auto. }
unfold YeR,Yl;split;[|split];rewrite Keep by(cbn;auto);assumption. }
assert(Raw:YEh t raw(YfDx bo stable)).
{ exists last,data,n,cap;split;[exact Hp|split;[apply Headers;auto|]].
split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&D);split;[lia|exact D]. }
split;[exact(YfEH t bo top raw _ L' Floor Raw)|].
exists raw,stable;split;[exact L'|split;[exact R'|split;[|exact Raw]]].
destruct Live as(buf&num&capacity&W&Rest);exists buf,num,capacity;split;[apply Headers;auto|exact Rest].
Qed.
Lemma YfEJ {F}(s:state 64 F)bo top hp raw stable:YfEF s bo top ->Yn s hp ->Yan s bo 40 raw ->Yan s bo 72 stable ->forall a,YfEG bo raw stable a -> (exists off,List.In off[40;72] /\a=(bo+n2w off)%w) \/ (w2n top<=w2n a/\w2n a+8<=w2n hp).
Proof.
intros((pub&Ptr&_&d&k&c&_&_&_&Floor&_) & (r&l&RR&RL&Live& (old&data&n&cap&H&Words&Pos&Size&Head&End&Sep)))Heap L R.
assert(E1:r=raw)by(pose proof(proj2 RR)as A;rewrite(proj2 L)in A;now injection A);subst r.
assert(E2:l=stable)by(pose proof(proj2 RL)as A;rewrite(proj2 R)in A;now injection A);subst l.
assert(E3:pub=raw)by(pose proof(proj2 Ptr)as A;change(Yl s bo 40=panSem.Word pub)in A;rewrite(proj2 L)in A;now injection A);subst pub.
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
destruct Live as(sd&sn&sc&SW&SP&SS&StableOld&SH&SE).
assert(Member:YfDx bo stable(stable+n2w 16)%w)by(right;right;exists 16;split;[cbn;auto|reflexivity]).
destruct(Sep _ Member)as(StableEnd&_);rewrite Yq in StableEnd by(pose proof(w2n_lt sd);lia).
intros a[[->|[->|(off&In& ->)]]|(off&In& ->)].
- left;exists 40;split;[cbn;auto|reflexivity].
- left;exists 72;split;[cbn;auto|reflexivity].
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt old);lia);lia.
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt old);lia);lia.
Qed.
End QbBi.
Module QbBj.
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
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaQ QbY Qdc QgI QaM Qab QY6.
Import Q0x Qafr Qd0 QaA QB3.
Lemma YfEK {F} mark p target:returned_tail mark p=Some target ->forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
induction p;intros Check root start st fin ret Path Run;cbn[returned_tail]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;try solve[injection Check as<-;exists st,fin;auto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E& ->).
exact(IHp Check _ _ _ _ _ R E).
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(QaA.YdO p1 p2 st fin ret(fun x y v E=>YfU p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E& ->).
exact(IHp Check _ _ _ _ _ R E).
Qed.
End QbBj.
Module QbBk.
Import Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBH QbBM Qil QjF QdI QG Qaf QJ SiteTracker QK1 QaW Qj9 Qag QY Qr8 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter= [Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import QiK QbBL QbBK.
Lemma YfEL input ctxt s0 k en x q args ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start emitter en ->YH ev ->Yhy en ev a ->scratchStart<=w2n a ->reached emitter en q x ->YJ q(strlit "log_append")args ->Yhy x ev a.
Proof.
intros D start C Entered Fr Fresh Low At Here;pose proof(YN _ _ C _ _ Entered)as Ce.
destruct(YfBV en x q args Ce At Here)as(test&Before&MarkTest).
apply(YuF en x ev a Fr Fresh);intros cell Above.
destruct(YfBe input ctxt s0 k en test x cell D C Entered ltac:(lia)Before MarkTest)as(st&log&Start&Path&Named&Fits&Prefix).
pose proof(YN _ _ C _ _ Start)as Code.
pose proof(YfBh st x test Code Path MarkTest)as Append.
rewrite(QbBM.YfBz input ctxt s0 k QG.entry_call start st log cell test x D(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.
Theorem YfEM input ctxt s0 k p en ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start prologue p ->reached prologue p emitter en ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yhy en ev a ->scratchStart<=w2n a ->YfAx en.
Proof.
intros D start C Root To Ev Fr Fresh Low q x args b ls rt At Here Enter.
pose proof(reached_trans _ _ _ _ _ _ To(Y8 _ _ _ _ At))as Site.
pose proof(YN _ _ C _ _ Root)as Cp;pose proof(YN _ _ Cp _ _ Site)as Cx.
assert(AtEmitter:=Y8 _ _ _ _ At).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Entered.
pose proof(YN _ _ C _ _ Entered)as Ce.
pose proof(YfEL input ctxt s0 k en x q args ev a D C Entered Fr Fresh Low AtEmitter Here)as Live.
destruct Live as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
pose proof(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Site))as Key.
assert(Mark:mark q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite site_list in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx Enter decl eq_refl eq_refl)as(w& -> &Read&E).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx Enter decl eq_refl eq_refl)as(log&_&_&Log).
exists ev,log,l,data;repeat split;try assumption;lia.
Qed.
Import QbP QcG Qah.
Local Example system_word:declared_word(strlit "vm_system_address")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfEN input ctxt s0 k p en t ev a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in reached QG.entry_call start prologue p ->reached prologue p emitter en ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yhy en ev a ->scratchStart<=w2n a ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall w,watch w ->w2n w+8<=w2n packet) ->evaluate(emitter,en)=(Some(panSem.Return ret),t) ->reg t/\forall w,watch w ->memory t w=memory en w.
Proof.
intros D start reg Root To Ev Fr Fresh Low Init Own Room Before Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as At.
refine(YfAz en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ret(path_mapped _ _ _ _ M At)Init Own Room Before _ _ Run).
- apply(Yse _ _ _ _ _ At);change(YiN s0(strlit "vm_system_address")).
exact(Y5x _ guestAst _ s0 false ltac:(discriminate)D system_word).
- exact(YfEM input ctxt s0 k p en ev a D(proj1 M)Root To Ev Fr Fresh Low).
Qed.
End QbBk.
Module QbBl.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJ QiZ QT.
Open Scope N_scope.
Definition YfEO(p:prog 64):=match p with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "log_append") |_=>false end.
End QbBl.
Module QbBm.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBM Qil QjF QG Qaf QJ SiteTracker QaW QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter= [Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import QiK QbBL QbBK QbBk.
  Lemma YfEP input ctxt s0 k en x q args a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start emitter en ->scratchStart<=w2n a ->reached emitter en q x ->YJ q(strlit "log_append")args ->memory x a=memory en a.
Proof.
intros D start C Entered Low At Here;pose proof(YN _ _ C _ _ Entered)as Ce.
destruct(YfBV en x q args Ce At Here)as(test&Before&MarkTest).
destruct(YfBe input ctxt s0 k en test x a D C Entered Low Before MarkTest)as(st&log&Start&Path&Named&Fits&Prefix).
pose proof(YN _ _ C _ _ Start)as Code.
pose proof(YfBh st x test Code Path MarkTest)as Append.
rewrite(QbBM.YfBz input ctxt s0 k QG.entry_call start st log a test x D(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.
End QbBm.
Module QbBn.
Import Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBM Qil QjF QG Qaf QJ SiteTracker Qag Qr8 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QB3 QbBj Qafr QfV Qaj QoD Qab QaA QaB QkZ Qao Qay QaG Qil QbBk Qav Qqp Qdc Qce QbH Qe3 Qfd QaS QbBl.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YfEQ {F}(en t:state 64 F)rv:mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Yx t=Yx en \/exists x body ls rt v z,reached emitter en log_site x/\ QJ.entry_call x(strlit "log_append")log_args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\Yx t=Yx z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@Yt3 F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YNu _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact Read.
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfEK _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaG log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Yqg in End;subst fin.
destruct(Yaz YA log_site x)as(cost&Work).
destruct(YCb _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|change(Yx last=Yx z');exact(f_equal Yx Back)]].
Qed.
Import Qaa QZ QU Qae Qad Qcu.
Local Example heap_checks:forallb(YaD YfEO writer_family)(functions guestAst)=true/\ check_marks[]emitter=true/\Yg8 emitter=true/\excludes_site Ynb Yno emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")YnL emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Import QbBm QfB Q4N QwM QQ QbBk QaS.
  Theorem YfER input ctxt s0 k en t ev rec hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcG en ev rec ->(forall a,YeP en ev a ->scratchStart<=w2n a) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->YcG t ev rec.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfEQ en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
apply(YoF en t ev rec Pk(YCh en t Me(YI _ _ _ _ Run Me))).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Yom emitter en(w2n hp)(proj1 Me)NoReset YfEO Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:YcG x ev rec).
{ apply(YoF en x ev rec Pk(YCh en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;exact(YfEP input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
pose proof(Yf92(set_locals ls(dec_clock x))z ev rec entry h v Px Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
apply(YoF z t ev rec Pz(YCh z t(YI _ _ _ _ Ex Mx)(YI _ _ _ _ Run Me))).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
Qed.
Import QbAq QCn QaQ Qaa QZ QIv.
  Lemma YfES {F}(s t:state 64 F)ev rec entry cursor rv i:YcG s ev rec ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->(i=8 \/i=88 \/i=232) ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)M Fr Hp Lim E Log I Run.
set(P:=fun a=>Yzu s tab ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[->| ->]];try(right;rewrite Off by lia;lia).
destruct(Y9S s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
assert(OwnP:YjJ s ev P).
{ destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[D|[->| ->]]W;[exact(Disj x D W)| |];destruct W as[(j&J&E2)|(Lo&Hi)];try(apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Off in E2 by lia;rewrite Yq in E2 by(change(dimword 64)with 18446744073709551616;lia);lia);rewrite Off in Lo,Hi by lia;lia. }
destruct(Yf8b s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;left;reflexivity)OwnP E Log Run)as(_&Keep).
destruct I as[->|[->| ->]];apply Keep;[right;left;reflexivity|left;left;reflexivity|right;right;reflexivity].
Qed.
Theorem YfET input ctxt s0 k en t ev rec hp rv i:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcG en ev rec ->(forall a,YeP en ev a ->scratchStart<=w2n a) ->(i=8 \/i=88 \/i=232) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory en(ev+n2w i)%w.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr I Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n(ev+n2w i)%w)by(rewrite Yq by(destruct I as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia).
destruct(YfEQ en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Yom emitter en(w2n hp)(proj1 Me)NoReset YfEO Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:YcG x ev rec).
{ apply(YoF en x ev rec Pk(YCh en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;exact(YfEP input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfES(set_locals ls(dec_clock x))z ev rec entry h v i Px Mx Fr Ptr(proj2 Bound)Name Log I Ex).
exact(YfEP input ctxt s0 k en x log_site log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.
Import QwM.
  Lemma YfEU {F}(s t:state 64 F)ev rec entry cursor rv tab a:YcG s ev rec ->Yl s ev 136=panSem.Word tab ->mapped s ->YH ev ->Yn s cursor ->w2n cursor<=w2n Yy ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yzu s tab ev a ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab0&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)T M Fr Hp Lim E Log A Run.
rewrite T in P136;injection P136 as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall b,Yzu s tab ev b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[->|[->|B]];try(right;rewrite Off by lia;lia).
destruct(Y9S s ev cursor tab keys nodes ord cap size stride Hp R Order b B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf8b s t ev entry cursor rv(Yzu s tab ev)M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_&Keep).
exact(Keep a A).
Qed.
Theorem YfEV input ctxt s0 k en t ev rec hp rv tab a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->YcG en ev rec ->(forall a,YeP en ev a ->scratchStart<=w2n a) ->Yl en ev 136=panSem.Word tab ->Yzu en tab ev a ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr T A Run.
assert(Own:forall b,Yzu en tab ev b ->YeP en ev b)by(intros b B;left;exists tab;split;[exact T|exact B]).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfEQ en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YN _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Yom emitter en(w2n hp)(proj1 Me)NoReset YfEO Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Pre:forall c,YeP en ev c ->memory x c=memory en c)by(intros c C;exact(YfEP input ctxt s0 k en x log_site log_args c D(proj1 M)Enter(Scr c C)At(conj eq_refl eq_refl))).
assert(Px:YcG x ev rec).
{ apply(YoF en x ev rec Pk(YCh en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yn in H;rewrite H in H0;injection H0 as<-;lia.
- exact Pre. }
assert(Tx:Yl x ev 136=panSem.Word tab)by(unfold Yl in*;rewrite(Pre _(Own _(or_intror(or_introl eq_refl))));exact T).
assert(Room:w2n tab+88<=dimword 64).
{ destruct Pk as(tab0&keys&nodes&ord&cap&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-;pose proof Order as(_&_&_&_&Top);pose proof(w2n_lt ev);lia. }
pose proof(proj2(Yf8g en x tab ev Room(fun c B=>Pre c(Own c(or_intror(or_intror B))))a)A)as Ax.
destruct(YdG x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(YdG x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfEU(set_locals ls(dec_clock x))z ev rec entry h v tab a Px Tx Mx Fr Ptr(proj2 Bound)Name Log Ax Ex).
exact(Pre a(Own a A)).
Qed.
End QbBn.
Module QXv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qme Qce QbH Qe3 Qfd QJ Qav Qca QaS QaV.
Open Scope N_scope.
Local Opaque evaluate.
Local Example writer_heap_checks: (check_marks[] (bodyof(strlit "move_ether"))=true/\Yg8(bodyof(strlit "move_ether"))=true/\ excludes_site Ynb Yno(bodyof(strlit "move_ether"))=true) /\ (check_marks[] (bodyof(strlit "run_precompile"))=true/\Yg8(bodyof(strlit "run_precompile"))=true/\ excludes_site Ynb Yno(bodyof(strlit "run_precompile"))=true) /\ (check_marks[] (bodyof(strlit "emit_transfer_log"))=true/\Yg8(bodyof(strlit "emit_transfer_log"))=true/\ excludes_site Ynb Yno(bodyof(strlit "emit_transfer_log"))=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y3f(r:option(result 64)):Yah r ->Yb2c r.
Proof. destruct r as[[| | | | |tag ex|evt]|];cbn;tauto. Qed.
  Theorem Y1W {F}(u t:state 64 F)f args body ls rt r low:code u=Yi ->(f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log") ->QJ.entry_call u f args body ls rt ->YaJ low(globals u) ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->YaJ low(globals t).
Proof.
intros C Name Entry Init Run Flow.
rewrite(entry_body u f args body ls rt C Entry)in Run.
destruct writer_heap_checks as((M1&W1&X1) & (M2&W2&X2) & (M3&W3&X3)).
destruct Name as[->|[->| ->]]; [exact(YGM _(set_locals ls(dec_clock u))t low r C M1 W1 X1 Init Run(Y3f r Flow)) |exact(YGM _(set_locals ls(dec_clock u))t low r C M2 W2 X2 Init Run(Y3f r Flow)) |exact(YGM _(set_locals ls(dec_clock u))t low r C M3 W3 X3 Init Run(Y3f r Flow))].
Qed.
End QXv.
Module QKN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QaF Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcm QbS Qa7 QEx Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 QeY Qbp QaP Qar Qa3.
Import SourceSemantics.
Import QmM.
Definition YfEW {F}(s t:state 64 F)k:=YbS s t k \/exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\YrB(w2n b)=false.
Lemma YfEX {F}(s t:state 64 F)ev rec k:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->YfEW s t k \/(YaE t ev rec/\Yeu s t ev rec).
Proof.
intros M Fr Gap Live(hp&fp&sp& (Hp&_) &_&Hi&_)Run Work.
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[left;now left|].
destruct(YrB(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybp(YaZ s)pc)in*.
destruct(Ye2F en u ev rec hp(w2n b)C Fetch M Fr(YcS s ev rec Live)Gap Hp Hi Live Call)as(Next&Keep).
right;split;[exact(YeG u t ev rec(f_equal(@Yx _)End)Next)|].
intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
Qed.
End QKN.
Module QDP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QRh Qbv QuB QCG Qbu Qes QuV Qap Qaa QZ Qa2 Qab.
Open Scope N_scope.
Definition YfEY(m:YFK)(ev rec:word 64)tail:=YcOG m ev rec tail&& (scratchStart<=?w2n(load_table m ev 8)).
Fixpoint parked_banks(m:YFK)(fs:list(word 64*word 64)):bool:=match fs with[]=>true|(ev,rec)::tail=>YfEY m ev rec tail&&parked_banks m tail end.
Lemma YfEZ root stack fs:nested_frames root stack fs ->match fs with[]=>False|(ev,rec)::tail=>forall p r,List.In(p,r)tail ->w2n ev+280<=w2n p/\YH p end.
Proof.
intros N;induction N as[ev rec F G|root stack p r tail ev rec N IH Fr Below Gap];[intros q u[]|].
destruct(YaK _ _ _ N)as((Fp&Sep&_) &_).
intros q u[Eq|In];[injection Eq as<- <-;split;[lia|exact Fp]|].
destruct(IH q u In)as(High&Fq);split;[lia|exact Fq].
Qed.
Lemma YfEa m m' fs: (forall p r,List.In(p,r)fs ->forall i,List.In i[8;16;232] ->load_table m' p i=load_table m p i) ->parked_banks m' fs=parked_banks m fs.
Proof.
induction fs as[|[p r]tail IH];[reflexivity|intros Same;cbn[parked_banks]].
assert(H:forall i,List.In i[8;16;232] ->load_table m' p i=load_table m p i)by(intros;apply(Same p r);cbn;auto).
unfold YfEY,YcOG;rewrite !H by(cbn;auto);rewrite IH;[reflexivity|].
intros u v In;apply(Same u v);now right.
Qed.
Lemma YfEb {F}(s t:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->parked_banks(memory t)tail=parked_banks(memory s)tail.
Proof.
intros Nest Keep;apply YfEa;intros p r In i I.
destruct(YfEZ _ _ _ Nest p r In)as(High&_&End&_).
change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
assert(A:w2n(p+n2w i)%w=w2n p+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold load_table;rewrite Keep;[reflexivity|lia].
Qed.
Import QOe.
Lemma YfEc {F}(s:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->Yhs s ev ->Yv8 s ev rec ->Yjb s ev ->YfEY(memory s)ev rec tail=true.
Proof.
intros Nest(b&h&c&fp&top&B&H&C&Size&Lim&Floor&Gap&Stack) (base&cap&top' &B' &C' &T&Order&Side)Space.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-.
unfold Yjb,Ybw in Space;rewrite H,C in Space;cbn in Space.
destruct(YdzW s root stack ev rec tail b h c top' Nest B H C Gap Side Size Lim Order)as(_&_&Paid).
unfold YfEY;apply Bool.andb_true_iff;split;[exact(Paid(proj1 Space))|].
apply N.leb_le;change(scratchStart<=w2n(theWord(Yl s ev 8)));rewrite B;exact Floor.
Qed.
Lemma YfEd {F}(s t:state 64 F)root stack ev rec tail floor:nested_frames root stack((ev,rec)::tail) ->floor<=w2n ev ->(forall a,floor<=w2n a ->memory t a=memory s a) ->parked_banks(memory t)((ev,rec)::tail)=parked_banks(memory s)((ev,rec)::tail).
Proof.
intros Nest Low Keep;apply YfEa;intros p r In i I.
assert(High:floor<=w2n p/\YH p).
{ destruct In as[Eq|In];[injection Eq as<- <-;split;[exact Low|exact(proj1(proj1(YaK _ _ _ Nest)))]|].
destruct(YfEZ _ _ _ Nest p r In);split;[lia|assumption]. }
destruct High as(High&_&End&_);change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
unfold load_table;rewrite Keep;[reflexivity|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QDP.
Module QkN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaa Qay Qao.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qhh Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qai Qbp QG QaP Qar Qa3.
Import SourceSemantics.
Import QKN QDP Qb0 QbJ.
Definition YWL {F}(start s:state 64 F):=exists ev rec tail root stack,YaE s ev rec/\nested_frames root stack((ev,rec)::tail) /\ spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack/\parked_banks(memory s)tail=true.
Lemma YfEe {F}(start s:state 64 F):YWL start s ->Ydzc start s.
Proof. intros(ev&rec&tail&root&stack&S&N&C&L&_);exists ev,rec,tail,root,stack;auto. Qed.
Lemma YfEf {F}(start s:state 64 F):Yoy s ->Ydzc start s ->YWL start s.
Proof.
intros(p&r&E&R&Tag)(ev&rec&tail&root&stack&S&Nest&Ch&Launch).
destruct(proj1 S)as(Ev&Cur&_);unfold YF in Ev;rewrite E in Ev;injection Ev as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YmQ s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
exists p,r,[],root,stack;auto 7.
Qed.
Lemma YfEg {F}(start s:state 64 F):YWL start s ->YWL start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks).
destruct(YZa start s(dec_clock s)root stack ev rec tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|auto].
Qed.
Theorem YfEh {F}(start s t:state 64 F)k:mapped s ->YWL start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k -> (YfEW s t k ->YWL start t) ->YWL start t.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks)Arena Run Work Rest.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfEX s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfEb s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec,tail,root,stack;auto 7.
Qed.
Lemma YfEi {F}(start s:state 64 F)child rec parent prev tail:YWL start s ->YaC s child rec((parent,prev)::tail) ->YfEY(memory s)parent prev tail=true.
Proof.
intros(ev&r&older&root&stack&Live&Nest&Spill&Launch&Banks)(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YmQ s child rec _ Spill _ C)as Eq;injection Eq as ->;apply Bool.andb_true_iff in Banks;exact(proj1 Banks).
Qed.
Definition YPs {F}(start:state 64 F):=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->YWL start x.
Lemma YfEj {F}(start:state 64 F):YPs start ->Ydze start.
Proof. intros All lower U P head pre At Prefix On Cut;exact(YfEe start pre(All lower U P head pre At Prefix On Cut)). Qed.
End QkN.
Module Q0R.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QGi Qcy QJ Qa3 FrameIterationWork Qbp Qcs Qow Qkz Qab QQ QN QT QaX QaH QGD QZ QaG QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaKL Qap Qbv QgV QGi Qwd Qbu.
  Lemma YfEk {F}(start s:state 64 F)lower rec:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock s ->YbMV start s rec ->Y2n(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true.
Proof.
intros M Base U P Cut(sp&fp&S&Fm&Site).
destruct(YcDl QG.entry_call start(lower+1)(clock s+1)ltac:(lia)U P)as(U' &P').
destruct(YcME start s sp fp M Base U' P' Site)as(End&Al&Order).
unfold load_table;change(Y2n(theWord(Yl s rec 48))(theWord(Yl s rec 56))=true).
rewrite S,Fm;change(Y2n sp fp=true);unfold Y2n;rewrite !andb_true_iff,N.leb_le,YcDe;auto.
Qed.
Theorem YfEl {F}(start s t:state 64 F)lower root stack child rec parent prev tail:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->lower<=clock s ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->launch_chain start s root prev stack ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) -> (forall i,List.In i[16;48;56] ->Yl t prev i=Yl s prev i) ->Y5l t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _((parent,prev)::tail) |- _=>destruct(YaK _ _ _ H)as((Fr&Gap&Rest) &_)end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:YH child|- _=>destruct H as(Low&_)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold load_table;change(Y2n(theWord(Yl t prev 48))(theWord(Yl t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(YfEk start s lower prev M Base U P Cut);assumption.
Qed.
End Q0R.
Module QbBo.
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
Import QT QN QU QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK Qc8 QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qhw Qaj QQ.
Import Qnk QcZ Qfv Qak QbF QaI QY QJ Qab QGD QSl.
  Theorem YfEm {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:reached root start YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->Yiz s(strlit "csnap"::YfL) ->YbMR start s sp fp ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists entry final out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\ clock t<=clock final/\clock final<=clock entry<=clock s/\globals entry=globals s/\Yju entry rec parent prev kind msg/\YbMV start entry rec/\ (forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path M Cur(Parent&Prev&Kind&Msg)Mark Mem Keys Launch Run.
assert(Path0:reached YnP s YaxO s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold YnP in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(Yfw YnP s s t _ _ _ _ _ ret Path0 Bound)as(vs&b&ls&sh&v&mid&last&Args&Lookup&_&Call&Here&Tail&End&_).
pose proof(Yp1 _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;destruct(_<=? 32)in Call;try discriminate Call;injection Call as _<-.
set(u:=set_var(strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s)))))in*.
assert(Ks:forall off key,List.In(off,key)YII ->off<104/\exists x,Ya u key x).
{ intros off key I;cbn[YII List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfL List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(YdAN YnP s YII u last rec ret Here M Cur Ks Tail)as(entry&final&out&Site&Me&Ge&Fields&Keep&Body&Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->Yl entry rec i=Yl s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with|-Yl _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(Yas _ _ _ _ Site). }
exists entry,final,out;split;[exact(reached_trans _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(Ya7 _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold Yl in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold Yju;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p&site&args&Visit&Called&Cut&Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal(@Yx F)End)Last))).
Qed.
End QbBo.
Module QbBp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import Qqa QmR Qav QnH Qeh.
Local Example child_start_cap:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbBp.
Module Q6Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import QbK Qaq QaV Qaf Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaf QaP Qa3.
Import SourceSemantics.
Import QbF Qaj QAP Qdx Qbf Qaq QbK QdI.
Lemma YfEn {F}(en z:state 64 F)a lower rr:code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yah rr ->lower<=clock z -> (forall site f args u body ls rt r t,YIC f=true ->YJ site f args ->reached prologue en site u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->lower<=clock t ->memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,Yx t=Yx u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:Yez prologue en P prologue).
{ refine(YAr prologue en P Frame(arithmetic_read_only prologue_reads) (fun f=>prologue_reads f||YIC f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(YdJ prologue_reads(@YbNM F)p Q u t r(YN _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+destruct Enter as(vs&_&L&_);pose proof(YN _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(YbNM _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z(reached_root _ _)eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Q6Y.
Module QbBq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbK Qaq QaV Qaf Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QEx Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG Qaf QaP Qa3.
Import SourceSemantics.
Import QbF Qaj QAP Qdx Qbf Qaq QbK QdI QQ.
  Lemma YfEo {F}(en z:state 64 F)(P:state 64 F->Prop)lower rr:code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yah rr ->lower<=clock z -> (forall u t,Yx t=Yx u ->P u ->P t) ->P en -> (forall site f args u body ls rt r t,YIC f=true ->YJ site f args ->reached prologue en site u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yah r ->lower<=clock t ->P u ->P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:Yez prologue en P prologue).
{ refine(YAr prologue en P Frame(arithmetic_read_only prologue_reads) (fun f=>prologue_reads f||YIC f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(YdJ prologue_reads(@YbNM F)p Q u t r(YN _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+destruct Enter as(vs&_&L&_);pose proof(YN _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(YbNM _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia)Prev).
}
apply(Plan en rr z(reached_root _ _)Init Run);destruct rr;[exact Flow|contradiction].
Qed.
  Definition YfEp {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,Yx y=Yx x ->mapped y ->Q y.
Lemma YfEq {F}(Q:state 64 F->Prop)u t:Yx t=Yx u ->YfEp Q u ->YfEp Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma YfEr {F}(Q:state 64 F->Prop)x:mapped x ->YfEp Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End QbBq.
Module Q8K.
Import Base.
Import list.
Import panLang.
Import panSem.
Import Qf5 Qta QaQ QzX QbK QE8 Qbf Qdb Qaj Qq3 SiteEm QaV QJ Qaf QN QT Qca Qaq.
Local Opaque evaluate.
Local Example dispatch_routes_portable:forallb(fun p=>forallb Yqy(callees p)) (invariant_sites YmL Yia)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfEs {F}(en t:state 64 F)r(frame:heap_assertion):code en=Yi -> (forall site s f args body ls rt,In site(invariant_sites YmL Yia) ->reached Yia en site s ->YJ site f args ->Yqy f=true ->QJ.entry_call s f args body ls rt ->forall a,cells frame a ->YpO a s body ls) ->evaluate(Yia,en)=(r,t) ->Yah r ->holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:Yez Yia en P Yia).
{ refine(YbQT Yia en P Same YmL YbQY Yia complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(YdJ _(@Yh3 F)p Pure s u o(YN _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:Yqy f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t(reached_root _ _)Own Run ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Q8K.
Module QZE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qv3 Qf9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QzE QEO.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S[].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f")then[(1%nat,64)]else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g")then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))]else[].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp[] [] [] [] (bodyof b2R)=true/\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true/\ root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque[b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma YfEt f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem YfEu b0 e0 de dv(s:state 64 F)dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YfEt b0 e0 de dv s dst). Qed.
Theorem YfEv b0 e0 q(s:state 64 F)f args:act isW3(bodyof b2R)start b0 e0 q s ->YJ q f args ->isW3 f=true ->exists rs,wreq3 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YfEt b0 e0 q s f args). Qed.
End Closed4.
End QZE.
Module Q8x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiZ Qeh PlacedSites HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qv3 Qf9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QzE Qy9 QIq.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition isWB f:=isW3 f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init")then Some[]else if bool_decide(f=strlit "fq12_inv")then match args with[d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000[] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5[].
Definition nTB:=iter3 30 nSB[].
Definition hasfld f:=match Qk2.params f with(k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with[]=>None|(y,_)::r=>if bool_decide(y=x)then Some n else pidx r x(S n)end.
Definition pnames f:=map fst(Qk2.params f).
Definition wrooms(f:funname):list(varname*N):=if memb(strlit "out")(pnames f)then[(strlit "out",3)]else if memb(strlit "pt")(pnames f)then[(strlit "pt",3)]else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):= (flat_map(fun p=>match pidx(Qk2.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[]end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r))closed5=true/\ forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque[nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma YfEw:chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YfEx f:memb f nSB=true ->fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(YsY f _ M)). Qed.
Lemma okH5:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem YfEy b0 e0 de dv(s:state 64 F)dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YfEw HGB okH5 sok5 YfEx b0 e0 de dv s dst). Qed.
Theorem YfEz b0 e0 q(s:state 64 F)f args:act isWB(bodyof r)start b0 e0 q s ->YJ q f args ->isWB f=true ->exists ie rs,iok ie s/\wreqB f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\ forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YfEw HGB okH5 sok5 YfEx b0 e0 q s f args). Qed.
End Closed5.
End Q8x.
Module QbBr.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzE Qf9 QBx Qk2 QMt Qta Qv3 ShaEffect RmdEffect QdF QFE QKJ QLB QLY QzX Qap QG QJ Qaq Qaf QN QT Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition omitted3:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:forallb(fun f=>YAz f||memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits:forallb(fun r=>forallb(fun f=>YeRZ isW3(Qf9.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases f:isW3 f=true ->YAz f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YsY in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YsY;exact Other.
- apply YsY in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->Yqy r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfF0 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeRX isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydi1 isW3 wreq3 spT3 _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQb r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQd r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQe r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YeRY s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeS6 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeS7 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YeRb isW3(Qf9.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbBr.
Module QbBs.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf9 QzE QZE QBx Qk2 QEO QMt Qta Qv3 QFE QLB QLY QzX Qap QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example batch1_call_check:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)YAz)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check:YVp isW3(Qf9.bodyof b2R)b2S YAz=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable r:In r closed ->Yqy r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YfF1 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeRX isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _[]scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(Ydxc r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ydxb r Batch)).
- exact(Ydxd r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)YAz b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxe r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YeRY s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YfF2 input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site b2R args ->QJ.entry_call caller b2R args(Qf9.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->YpO a caller(Qf9.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yqy b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller b2R args(Qf9.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeRX isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf9.bodyof b2R)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEt).
- exact(YfEu scratchStart en(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW3(Qf9.bodyof b2R)en b2S YAz b be p s f actual(proj1 Map)batch4_call_check At Called Summary)as Standard.
pose proof(YEF caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEv scratchStart en(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YeRY s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbBs.
Module QbBt.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf9 QDd QBx Qk2 QMt QNd Qta QLY Qr8 Qan QmQ QwJ QgF Qag QJ Qaf Qaq QG QN QT QaQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition YfF3(args:list(exp 64)):bool:=match nth_error args 1 with|Some(Const size)=>bool_decide(size=n2w 64) |_=>false end.
Local Example signature_keccak_arguments:forallb(fun r=>YeRZ isW1(Qf9.bodyof r)(rootS r) (strlit "keccak256")YfF3)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Example signature_keccak_keys:forallb(fun r=>keeps_key(strlit "keccak_st")YWF(Qf9.bodyof r) &&keeps_key(strlit "keccak_pad")YWF(Qf9.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Example observed_keccak_decl:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)], (Yh guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->Yqy r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YfF4 input ctxt initial k site caller r args ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->let en:=set_locals ls(dec_clock caller)in forall b entry p s actual bd actual_ls actual_rt ret t,act isW1(Qf9.bodyof r)en b entry p s ->YJ p(strlit "keccak256")actual ->QJ.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:YO3 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Enter)as(Map&Rooms&_&_&Alloc).
assert(Code:code en=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as Path.
pose proof(YN _ _ Code _ _ Path)as SiteCode.
destruct(Ydy3 r scratchStart en Batch Code Hd(N.le_refl _)Alloc Rooms b entry p s(strlit "keccak256")actual At Call eq_refl)as(rs&Need&Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(YeRb isW1(Qf9.bodyof r)en(rootS r) (strlit "keccak256")YfF3 b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as<-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(YdG s(strlit "keccak256")[source;Const(n2w 64);dest]bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)as(out& -> &EvalOut&Out).
destruct(YdG s(strlit "keccak256")[source;Const(n2w 64);dest]_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)as(n&_&EvalLen&Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as<-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(YeP8 input ctxt initial k site caller Decls Visit Mark)as(_&StatePtr&PadPtr&AlignState&AlignPad&StateRoom&PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState&KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState&ClosedPad).
pose proof(proj2(Yaf _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(Yaf _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n YG<=scratchStart)by(vm_compute;discriminate).
assert(Fits:YzR frame YcZ YcY out).
{ repeat split;intros a Cell[Hit _];specialize(Above a Cell);lia. }
exact(YbJG(set_locals als(dec_clock s))t YcZ YcY out 64 ret SiteCode StateAt PadAt Out Len ltac:(vm_compute;reflexivity)AlignState AlignPad ltac:(lia)ltac:(lia)ltac:(lia)Return frame Fits Own).
Qed.
End QbBt.
Module QbBu.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QDd Qf9 QBx Qk2 QMt Qta Qv3 QFE QLB QLY QzX Qap QbBt QzW Qca Qav QY QdF QG QJ Qaq Qaf QN QT QaQ Qrv Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:forallb(YaD byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper f:=YAz f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->Yqy r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem YfF5 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeRX isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydy0 r Batch)).
- exact(Ydy2 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)signature_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydy3 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YeRY s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YHM s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Ykr de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf9.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YeRW caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply Y1M.
pose proof(YdyN r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(YeI _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaR _ _ division_without_bytes bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcD s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yjx a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yjx a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfF4 input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yjx a(memory s a))Fits Own).
Qed.
End QbBu.
Module QbBv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QCI QaO Qam QaB QcB Qad Qk2 Qag ProtectedGlobal QuK QN QT QJ Qwg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfF6(g:fmap mlstring(panSem.v 64)):Prop:=exists gamma exponents,FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\ FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\ gamma<>n2w 0/\w2n gamma+384<=scratchStart/\w2n exponents+352<=scratchStart.
Definition YfF7 {F}(s:state 64 F):Prop:=YfF6(globals s).
Definition YfF8:=[strlit "bn_gamma";strlit "bn_expw"].
Definition YfF9:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Local Abbreviation bn_initializer:=(Yh guestFn_bn254_init).
Local Definition YfFA:exp 64:=Cmp NotEqual(Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition YfFB:prog 64:=If YfFA(panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition YfFC key left right:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition YfFD:=YfFC(strlit "bn_gamma")6 64.
Local Definition YfFE:=YfFC(strlit "bn_expw")44 8.
Local Definition YfFF:prog 64:=match bn_initializer with Seq _(Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition YfFG:=after_stores 12 YfFF.
Local Definition YfFH:prog 64:=match YfFG with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:bn_initializer=Seq YfFB(Seq YfFD YfFF) /\ YfFG=Seq YfFE YfFH.
Proof. split;reflexivity. Qed.
Local Lemma YfFI {F}(s:state 64 F)gamma:FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->eval s YfFA=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold YfFA;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.
Local Lemma YfFJ {F}(s:state 64 F)gamma:FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->evaluate(YfFB,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn YfFB);cbn[YfFB evaluate_body].
rewrite(YfFI s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test; [apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.
Theorem YfFK {F}(s:state 64 F)gamma:FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(YfFJ s gamma Pointer Nonzero);reflexivity.
Qed.
Local Lemma YfFL {F}(s:state 64 F)key e n:eval s e=Some(ValWord(n2w n)) ->evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=evaluate(Ymm key n,s).
Proof.
intro Exact;unfold Ymm.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.
Local Lemma YfFM {F} n p(s t:state 64 F)ret:evaluate(p,s)=(Some(panSem.Return ret),t) ->exists en,globals en=globals s/\code en=code s/\ evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Write&Tail).
destruct(IH _ _ Tail)as(en&Globals&Code&Rest).
exists en;split;[rewrite Globals;exact(proj2(Ybr _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.
Theorem YfFN {F}(s t:state 64 F)hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->sourceBase<=w2n hp<=w2n Yy ->evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->YfF7 t.
Proof.
intros Code Zero Heap(Low&High)Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn YfFB)in Run;cbn[YfFB evaluate_body]in Run.
rewrite(YfFI s(n2w 0)Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(YaG YfFD YfFF s t ret eq_refl Run)as(u&GAllocate&Gamma).
unfold YfFD,YfFC in GAllocate;rewrite(YfFL s(strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)])384 eq_refl)in GAllocate.
destruct(Ytu s u(strlit "bn_gamma")384 hp Code Heap High ltac:(vm_compute;reflexivity)GAllocate)as(Grow&NextLimit&_&GGlobals).
set(next:=Yac hp(n2w 384))in*.
destruct(YfFM 12 YfFF u t ret Gamma)as(v&Before&CodeBefore&Exp).
change(evaluate(YfFG,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(YaG YfFE YfFH v t ret eq_refl Exp)as(w&EAllocate&End).
unfold YfFE,YfFC in EAllocate;rewrite(YfFL v(strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)])352 eq_refl)in EAllocate.
assert(Cv:code v=Yi).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(Ytu v w(strlit "bn_expw")352 next Cv NextHeap NextLimit ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom&ExpLimit&_&ExpGlobals).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(Yao _ _(Yb2j _) (YfFH,w)Cw ltac:(vm_compute;reflexivity)_ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(Yao _ _(Yb2j _) (YfFH,w)Cw ltac:(vm_compute;reflexivity)_ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n Yy)with scratchStart in*.
split.
+intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.
Lemma YfFO {F}(s:state 64 F)p t:YfF7 s ->child_run bn_initializer s p t ->YbLi YfF8 p/\YfF7 t.
Proof.
intros Live Step;pose proof Live as(gamma&exponents&G&E&NZ&B&C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(YfFB,s)=(None,_)|-_=>rewrite(YfFJ s gamma G NZ)in Run;discriminate Run end.
Qed.
End QbBv.
Module QbBw.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qag Qwg QbI QJ Qaf QN SiteTracker.
Open Scope N_scope.
Section GuardedGlobals.
Context {F:Type} (keys:list mlstring) (valid:fmap mlstring(panSem.v 64) ->Prop).
Hypothesis agrees:forall g h, (forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Variable guarded:prog 64 ->Prop.
Hypothesis Yb9C:forall p(s:state 64 F),guarded p ->Y1y valid 0 p s.
Hypothesis guarded_child:forall p(s:state 64 F)q u,guarded p ->valid(globals s) ->child_run p s q u ->YbLi keys q/\ valid(globals u).
Hypothesis checked_entry:forall(s:state 64 F)f args body ls rt,code s=Yi ->QJ.entry_call s f args body ls rt ->guarded body \/YbLi keys body.
Local Definition screened p:=guarded p \/YbLi keys p.
Local Opaque evaluate Yi.
Local Lemma YfFP p(s:state 64 F)q u:YbLi keys p ->lchild p s q u ->YbLi keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.
Local Lemma checked_child p(s:state 64 F)q u:code s=Yi ->YbLi keys p ->child_run p s q u ->screened q.
Proof.
intros Code Check Step.
destruct(YdNC p s q u Step)as[Local|(f&args&ls&rt&_&Entry& ->)].
- right;exact(YfFP p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.
Local Lemma YfFQ(x:prog 64*state 64 F) :code(snd x)=Yi ->screened(fst x) ->Y1y valid 0(fst x) (snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code[Guard|Check];[exact(Yb9C p s Guard)|].
refine(YbLn keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=Yi).
{ exact(YN p s Code q u(reached_child _ _ _ _ _ _(reached_root p s)Step)). }
exact(IH(q,u)(YPw _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.
Theorem YfFR root(start:state 64 F) :code start=Yi ->YbLi keys root ->valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Code Check First p s Route.
assert(Each:screened p/\ valid(globals s)).
{ induction Route as[|a en b out Route[Safe Live]Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+assert(Ce:code en=Yi)by exact(YN _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->Y1y valid 0 q u).
{ intros q u Edge.
pose proof(YN _ _ Code _ _(reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(YfFQ(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
*exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)Live).
*exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)Live).
*exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live).
*exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End QbBw.
Module QbBx.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBv QbBw Qwg Qag Qs9 QN QT QJ QvK Qta Qmf QzR Qmo Qbq Qar QQ Qbs QcW Qva QaA Qak Qaw QG Qah QY Qk2.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation init_body:= (Yh guestFn_bn254_init).
Local Definition YfFS:=strlit "bn254_init".
Local Definition YfFT p:=keeps_key(strlit "bn_gamma") (fun _=>true)p&&keeps_key(strlit "bn_expw") (fun _=>true)p.
Local Definition YfFU(e:funname*(list(varname*shape)*(prog 64*shape))) :=bool_decide(fst e=YfFS) ||YfFT(fst(snd(snd e))).
Local Example bn_entries_checked:forallb YfFU(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:FLOOKUP Yi YfFS=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YfFV p:YfFT p=true ->YbLi YfF8 p.
Proof.
unfold YfFT,YfF8;rewrite andb_true_iff;intros[A B]k[<-|[<-|[]]];assumption.
Qed.
Local Lemma YfFW {F}(s:state 64 F)f args body ls rt:code s=Yi ->QJ.entry_call s f args body ls rt ->body=init_body \/YbLi YfF8 body.
Proof.
intros Code(vs&Args&Lookup&Tick).
destruct(bool_decide(f=YfFS))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(Yal _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _(Qs9.guest_table_in _ _ Decl))as Check.
unfold YfFU in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(YfFV _ Check).
Qed.
Local Lemma YfFX g h: (forall k,In k YfF8 ->FLOOKUP h k=FLOOKUP g k) ->YfF6 g ->YfF6 h.
Proof.
intros Same(gamma&exponents&G&E&NZ&B&C).
exists gamma,exponents;rewrite(Same(strlit "bn_gamma")),(Same(strlit "bn_expw"))by(cbn[YfF8 In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.
Lemma YfFY {F}(s:state 64 F):YfF7 s ->evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma&exponents&G&E&NZ&B&C).
exact(YfFK s gamma G NZ).
Qed.
Theorem YfFZ {F} p(s:state 64 F):code s=Yi ->YfFT p=true ->YfF7 s ->forall q t,reached p s q t ->YfF7 t.
Proof.
intros Code Check First.
refine(YfFR YfF8 YfF6 YfFX(fun body=>body=init_body)_ _ YfFW p s Code(YfFV _ Check)First).
- intros body en ->r out Run _ _ Live.
rewrite(YfFY en Live)in Run;injection Run as<- <-;exact Live.
- intros body en q out ->Live Step;exact(YfFO en q out Live Step).
Qed.
Local Definition YfFa:=fst(split_sequence 7 YpZ).
Local Definition YfFb:=fst(split_sequence 6 Ypq).
Local Definition YfFc:prog 64:=panLang.Call(Some(None,None))YfFS[].
Local Definition YfFd:=snd(split_sequence 8 YpZ).
Local Definition YfFe f:=YSS f&&negb(bool_decide(f=YfFS)).
Local Example bn_cold_closed:forallb(Qag.entry_ok(strlit "bn_gamma")YfFe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_startup_checked:init_spine YO3 YSS 8 YpZ=true/\ arena_check YA8 YfFb=true/\ keeps_key(strlit "bn_gamma")YfFe YfFa=true/\ YfFT YfFd=true/\ declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque YfFa YfFb YfFd.
Local Lemma YfFf {F} a b(s t:state 64 F):evaluate(Seq a b,s)=(None,t) ->exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.
Local Transparent YfFa YfFb.
Local Lemma YfFg {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->evaluate(fst(split_sequence 8 YpZ),s)=(None,t) ->YfF7 t.
Proof.
intros Map Base Zero Boot.
pose proof(Ya0j 7(fst(split_sequence 8 YpZ))s)as Split.
change(evaluate(fst(split_sequence 8 YpZ),s)=evaluate(Seq YfFa(Seq YfFc panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(YfFf _ _ _ _ Boot)as(en&Prefix&Rest).
destruct(YfFf _ _ _ _ Rest)as(done&Init&End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as<-.
pose proof(YI _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_&ArenaCheck&KeepGamma&_&_).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(Yao _ _ bn_cold_closed(YfFa,s) (proj1 Map)KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:YZ en).
{ change(evaluate(Seq YgO YfFb,s)=(None,en))in Prefix.
destruct(YfFf _ _ _ _ Prefix)as(mid&Mem&Tail).
exact(YwS YA8 YK5 _ ArenaCheck mid en None(YI _ _ _ _ Mem Map)(Yzy s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp&fp&sp& (Heap&_&_) & (Low&High&_)).
destruct(YbP _ _ _ _ _ Init Logic.I)as(vs&body&ls&sh&value&out&Args&Lookup&Return&_& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 At)bn_init_decl Lookup)as ->.
exact(YfFN(set_locals ls(dec_clock en))out hp value(proj1 At)Gamma Heap(conj Low High)Return).
Qed.
Local Transparent Yi YfFd.
Theorem YfFh input ctxt initial k site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YO3 site=true ->forall p t,reached site caller p t ->YfF7 t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ Decls).
destruct bn_startup_checked as(Spine&_&_&Safe&CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(YbfV(strlit "bn_gamma")(n2w 0)guestAst _ initial false(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&used&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Lookup&Tick);unfold lookup_code in Lookup;rewrite(proj1 Map),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybdp YO3 YSS 8 YpZ main site caller(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)as(ready&Boot&At).
change(reached YfFd ready site caller)in At.
pose proof(YfFg main ready Map Base Zero Boot)as Rooms.
pose proof(YI _ _ _ _ Boot(Map:mapped main))as Ready.
exact(YfFZ YfFd ready(proj1 Ready)Safe Rooms p t(reached_trans _ _ _ _ _ _ At Tail)).
Qed.
Lemma bn_workspace_okG {F}(s:state 64 F):YfF7 s ->okG scratchStart YfF9 s.
Proof.
intros(gamma&exponents&G&E&NZ&B&C)key size ptr Member Bind.
cbn[YfF9 In]in Member;destruct Member as[Eq|[Eq|[]]];injection Eq as<- <-.
- rewrite G in Bind;injection Bind as<-;exact B.
- rewrite E in Bind;injection Bind as<-;exact C.
Qed.
End QbBx.
Module QbBy.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QbBv QbBx Q8x QMt Qta Qv3 Qk2 Qf9 QG QJ Qaq QN QT QY QQ Qae Qca.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma batch5_portable r:In r closed5 ->Yqy r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example batch5_keeps_statics:forallb(fun r=>root_keeps(Qf9.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfFi input ctxt initial k site caller r args ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->let en:=set_locals ls(dec_clock caller)in mapped en/\ (forall y sh args0 tail s,reached(Qf9.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->exists hp,Yn s hp/\w2n hp<=scratchStart) /\ (forall p s,reached(Qf9.bodyof r)en p s ->YfF7 s/\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YO3 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply reached_trans;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(YfFh input ctxt initial k site caller Decls Visit Mark p s FromCaller)as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart(Qf9.bodyof r)en(proj1 Map) (proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++YfF9)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.
Theorem YfFj input ctxt initial k site caller p s args body ls rt r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YO3 site=true ->reached site caller p s ->YJ p(strlit "bn254_init")args ->code s=Yi ->QJ.entry_call s(strlit "bn254_init")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(YfFh input ctxt initial k site caller Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qca.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(Yh guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(YfFY _ Warm)in Run;injection Run as<- <-;reflexivity.
Qed.
End QbBy.
Module QbBz.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8x Qf9 QzE Qk2 QIq QbBy Qta QFE QKJ QLB QLY Qr8 QzX Qap QG QJ Qaq Qaf QN QT QY Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition pairing_helper f:=YAz f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:forallb(fun r=>YVp isWB(Qf9.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable r:In r closed5 ->Yqy r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->YpO a s body ls.
Theorem YfFk input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf9.bodyof r)en p s ->YJ p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YO3 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFi input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf9.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YeRX isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(YfEw r Batch)Room(okH5 _ _)(sok5 _)(YfEx)).
- exact(YfEy r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isWB(Qf9.bodyof r)en nSB pairing_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEz r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YeRY s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFj input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfEz r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(YdG s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbBz.
Module QbC0.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6R QHE QU QN QT Qa3W Qa2a Qea.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfFl {F}(s:state 64 F)key:Prop:=exists base,Ya s key base/\Yb3N base.
Theorem YfFm {F}(s t:state 64 F)dst shift degree ret a:code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->Ya s(strlit "db")(n2w degree) ->shift+degree<13 ->w2n dst+416<=scratchStart ->scratchStart<=w2n a ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(Yaiv s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold YaUE;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite YxH in Eq by(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
Import Qa3a Qa3V QaZ QaN Qix Qbf Qdb Qbe QaC.
Local Ltac array_name:=cbn[YTM map In];auto 8.
Theorem YfFn {F}(s t:state 64 F):code s=Yi -> (forall key,In key YTM ->YfFl s key) ->evaluate(YajF,s)=(None,t) ->forall key,In key YTM ->YfFl t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a&R0&A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b&R1&B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x&S0&X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y&S1&Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp&Tmp&T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q&Q&Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_&Bound&_);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(YajJ s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)as(R0' &R1' &S0' &S1' &Tmp' &_).
assert(Q':Ya t(strlit "q")q).
{ unfold Ya;rewrite(Ybg(strlit "q")YajF eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[YTM map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.
Theorem YfFo {F}(s t:state 64 F)tmp a:code s=Yi ->Ya s(strlit "tmp")tmp ->w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->evaluate(YajF,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(Ya5 _ _ _ _ Run)as(v&Copy&Decl).
destruct(Yd3 _ _ _ _ _ _ Decl)as(j&z& [= <-] &Tail& ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(Ya5 _ _ _ _ Tail)as(u&Loop&Swap).
destruct(Qix.copy_call_range s v(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416 Code Tmp eq_refl ltac:(vm_compute;reflexivity)ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)Copy)as(Locals&Copied).
assert(TmpStart:Ya entry(strlit "tmp")tmp).
{ unfold entry,Ya;cbn[set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(YdJ _(@Yh3 F)Yain eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->YaUE tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite YxH in Eq by(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(Yaj2 entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End QbC0.
Module QbC1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa6R Qva Qk2 QBx QU QT QN Qca QbC0 QzX QLB QfV Qr8 QG0 QJ Qq3 SiteEm Qrv QbI.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfFp:=fst(split_sequence 9 Yb3U).
Definition YfFq:=match snd(split_sequence 9 Yb3U)with Seq p _=>p|_=>panLang.Skip end.
Definition YfFr:=match snd(split_sequence 9 Yb3U)with Seq _ p=>p|_=>panLang.Skip end.
Lemma YfFs {F}(s:state 64 F):evaluate(Yb3U,s)=evaluate(Seq YfFp(Seq YfFq YfFr),s).
Proof. exact(Ya0j 9 Yb3U s). Qed.
Local Definition YfFt:renv:=(strlit "d",384)::map(fun x=>(x,416))YTM.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition YfFu f args:=if arithmetic_function 20 f then Some[]else wreq1 f args.
Local Definition YfFv f:bool:=arithmetic_function 20 f||memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition YfFw f:=negb(bool_decide(f=strlit "alloc")).
Local Definition YfFx p:bool:=match p with Store dst _=>match Ykr dst with Some _=>false|None=>true end|_=>true end.
Local Definition YfFy p:bool:=chk summarized YfFu no_span ordinary[] []YfFt[]p&&forallb YfFv(Qca.callees p) &&forallb YfFw(Qca.callees p) &&forallb(fun q=>YeQz q&&YfFx q)(Qca.subs p) &&YqZ p.
Local Example inverse_prefix_checked:YfFy YfFp=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:YfFy YfFr=true.
Proof. vm_compute;reflexivity. Qed.
Import SiteTracker QKJ.
Local Opaque Yi YfFp YfFr.
Local Lemma YfFz {F}(s:state 64 F)out: (forall key,In key YTM ->YfFl s key) ->Ya s(strlit "d")out ->w2n out+384<=scratchStart ->okH scratchStart YfFt s.
Proof.
intros Rooms D Output key size ptr[Item|Item]Read.
- injection Item as<- <-;unfold Ya in D;rewrite D in Read;injection Read as<-;exact Output.
- apply in_map_iff in Item as(name&Eq&Member).
injection Eq as<- <-.
destruct(Rooms name Member)as(base&Has&_&Fits&_).
unfold Ya in Has;rewrite Has in Read;injection Read as<-;exact Fits.
Qed.
Local Example Yq3:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YfG0 {F} root(start:state 64 F)a:code start=Yi ->YfFy root=true ->okH scratchStart YfFt start ->scratchStart<=w2n a ->YeR0 a root start.
Proof.
intros Code Check Input Above.
unfold YfFy in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body&Calls) &NoAlloc) &Sites) &Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof Yq3;lia).
assert(Alloc:forall y sh args tail s,lreach root start(DecCall y sh(strlit "alloc")args tail)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(YK4 root(DecCall y sh(strlit "alloc")args tail) (strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok[]start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->exists se env ix,chk summarized YfFu no_span ordinary[]se env ix p=true/\ okH scratchStart env s/\okIx ix s/\sok se s).
{ intros p s At.
exact(Ydho summarized YfFu no_span ordinary[]scratchStart root start Code Hd(N.le_refl _)Alloc Globals[]YfFt[]p s Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,lreach root start(fst x)(snd x) ->YeR0 a(fst x)(snd x)).
{ induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=Yi)by exact(Ydb root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers&Ordinary).
destruct(ReachedCheck p s At)as(se&env&ix&Valid&Room&Indices&Shapes).
refine(YeR1 a p s(Y6i _ _ _ _ Code Writes(Y8 _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+intros dst v Address Value.
cbn[YfFx]in Ordinary;destruct(Ykr e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply Y1M.
exact(N.le_trans _ _ _(Ydhp summarized YfFu no_span ordinary[]scratchStart se env ix e e0 s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(Ydhq summarized YfFu no_span ordinary[]scratchStart se env ix e e0 s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(YPw _ _ _ _(Ys6 _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(YK4 _ _ _ _ Member Here))as Known.
unfold YfFv in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+intros r t Eval _.
destruct Entry as(vs&Args&Lookup&Tick);rewrite Cs in Lookup.
pose proof(@Yt3 F 20 f Arithmetic vs body ls rt Lookup(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+change(memb f(map strlit["memzero";"memcpy";"heap_release"])=true)in Known;apply YsY in Known.
destruct(Ydhs summarized YfFu no_span ordinary[]scratchStart env ix f args s Hd(Ydhr summarized YfFu no_span ordinary[]se env ix p f args Valid Here)eq_refl Room Indices(Globals _ _ At))as(rs&Need&Fits).
unfold YfFu in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
*apply(YHM s _ args body ls rt a Cs Entry).
exact(Ydip s args body ls rt scratchStart rs Cs Entry Need Fits Yq3 a Above).
*apply(YHM s _ args body ls rt a Cs Entry).
exact(Ydiq s args body ls rt scratchStart rs Cs Entry Need Fits Yq3 a Above).
*intros r t Eval _.
exact(YeRJ s t(strlit "heap_release")args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.
Theorem YfG1 {F} p(s:state 64 F)out a:p=YfFp \/p=YfFr ->code s=Yi -> (forall key,In key YTM ->YfFl s key) ->Ya s(strlit "d")out ->w2n out+384<=scratchStart ->scratchStart<=w2n a ->YeR0 a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:YfFy p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(YfG0 p s a Code Check(YfFz s out Rooms D Out)Above).
Qed.
End QbC1.
Module QbC2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import QNg Qa2u QNf QaC QaZ QfR Qa20 QfV QvM QaO QU QT QN Qea QbC0 Qa6R QHE QQ QaN QNe Qa2a QcL Qa7 Qa3Z.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfG2 {F} name sh f es p(s t:state 64 F)r:resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\ evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\ t=YcX s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];try solve[intros[= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros[= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.
Local Lemma YfG3 v:shape_of v=YhN ->exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=YhN)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.
Local Lemma YfG4 {F}(s t:state 64 F)q d n cf x a:Ya s(strlit "q")q ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->w2n q+416<=scratchStart ->scratchStart<=w2n a ->evaluate(Store YaVN(Var Local(strlit "cf")),s)=(None,t) ->memory t a=memory s a.
Proof.
intros Q D Nn Bound V(w0&w1&w2&w3& -> &Num)Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVN=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[YaVN YaVM eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(YaSm s t YaVN(Var Local(strlit "cf"))q(32*(d-n))w0 w1 w2 w3 At V StoreRun a).
assert(Apart:YaUE q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite YxH in Eq by(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite<-N.add_assoc.
repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.
Local Lemma YfG5 {F}(s t:state 64 F)base:code s=Yi ->Ya s(strlit "r0")base ->YAD s base ->evaluate(YaVE(strlit "r0"),s)=(None,t) ->exists fuel,YaWz t base fuel.
Proof.
intros Code Base Access Run.
destruct(YaVG s t _ base Code Base Access Run)as(v&Locals&Mem&Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> &_)|(d&D& -> &_&Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold YZI,Yvj in*;rewrite Mem;exact Above.
Qed.
Theorem YfG6 {F}(s t:state 64 F)dst src qb d n a:mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->n<=d<13 ->Yb3N dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->evaluate(division_iteration,s)=(None,t) ->memory t a=memory s a/\exists fuel,YaWz t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(Yd3 _ _ _ _ _ _ Run)as(top&lead&_&Bind& ->).
set(st:=set_var(strlit "top")top s)in*.
destruct(YfG2 _ _ _ _ _ _ _ None Logic.I Bind)as(vs&body&ls&rt&cf&z&finish&Args&Lookup&Mul&Shape&Tail& ->).
destruct(YfG3 cf Shape)as(x&Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Lookup(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya5 _ _ _ _ Tail)as(mid&StoreRun&Rest).
assert(Locals:Ya sc(strlit "q")qb/\Ya sc(strlit "d0")(n2w d) /\ Ya sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc&Dc&Nc&Cf).
pose proof(YfG4 sc mid qb d n cf x a Qc Dc Nc Degree Cf Number Qroom Above StoreRun)as StoreMemory.
destruct(QaO.Ybr _ _ _ _ StoreRun)as(Lm&_).
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:Ya mid(strlit "r0")dst/\Ya mid(strlit "r1")src/\ Ya mid(strlit "d0")(n2w d) /\Ya mid(strlit "d1")(n2w n) /\ Yqb mid(strlit "cf")x).
{ unfold Ya,Yqb;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0&M1&Md&Mn&Mx).
destruct(Ya5 _ _ _ _ Rest)as(u&Reduce&Scan).
destruct(YaVI mid u dst src d n x Cm M0 M1 Md Mn(proj1 Degree)Mx Reduce)as(en&last&ret&SubArgs&Db&EnMem&Sub&UMem&UL).
destruct SubArgs as(EnCode&EnDst&_&Sh&_).
pose proof(YfFm en last dst(d-n)n ret a EnCode EnDst Sh Db ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:Ya u(strlit "r0")dst)by(unfold Ya;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(YI _ _ _ _ Reduce(YI _ _ _ _ StoreRun(YI _ _ _ _ Mul Map))). }
pose proof(Yb3O u dst Um Room)as Access.
destruct(YfG5 u finish dst(proj1 Um)U0 Access Scan)as(fuel&Index).
destruct(YaVG u finish _ dst(proj1 Um)U0 Access Scan)as(_&_&Scanned&_).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree&Cap&Rank&Word&TailZero)].
+left;destruct Neg as(-> &Word);split;[reflexivity|].
apply YcJ;[discriminate|apply YcJ;[discriminate|exact Word]].
+right;exists degree;repeat split;try assumption.
apply YcJ;[discriminate|apply YcJ;[discriminate|exact Word]].
Qed.
Import Qq3.
Lemma YfG7 {F} g body P(s t:state 64 F)a: (forall(u v:state 64 F)flag r,P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->evaluate(body,dec_clock u)=(r,v) ->resumes r ->P v/\memory v a=memory u a) ->P s ->evaluate(While g body,s)=(None,t) ->P t/\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as<-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as<-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next&Mem).
all:rewrite<-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.
Lemma YfG8 {F}(s t:state 64 F): (forall key,In key YTM ->YfFl s key) ->evaluate(While YT4 division_iteration,s)=(None,t) ->forall key,In key YTM ->YfFl t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base&Bound&Span).
assert(Check:framed key(While YT4 division_iteration)=true).
{ cbn[YTM map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. }
exists base;split;[|exact Span].
unfold Ya in*;rewrite(Ybg key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.
Definition YfG9 {F}(s:state 64 F):Prop:=Ya s(strlit "d0")(n2w 0-n2w 1)%w \/exists d,d<13/\Ya s(strlit "d0")(n2w d).
Local Lemma YfGA {F}(s:state 64 F)n flag:n<13 ->YfG9 s ->Ya s(strlit "d1")(n2w n) ->eval s YT4=Some(ValWord flag) ->flag<>n2w 0 ->exists d,n<=d<13/\Ya s(strlit "d0")(n2w d).
Proof.
intros N[Neg|(d&D&Word)]Nn Guard Nonzero.
- rewrite(YajC s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(YajB s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.
Local Lemma YfGB {F}(s:state 64 F)dst fuel:YaWz s dst fuel ->YfG9 s.
Proof. intros[(_&Word)|(d&D&_&Word&_)];[left;exact Word|right;exists d;auto]. Qed.
Theorem YfGC {F}(s t:state 64 F)dst src qb n a:mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qb ->Ya s(strlit "d1")(n2w n) ->n<13 ->YfG9 s ->Yb3N dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->evaluate(While YT4 division_iteration,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u/\Ya u(strlit "r0")dst/\ Ya u(strlit "r1")src/\Ya u(strlit "q")qb/\ Ya u(strlit "d1")(n2w n) /\YfG9 u).
refine(proj2(YfG7 _ _ P s t a _(conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r(M&Dr&Sr&Qr&Nr&I)G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;exact(False_rect _(YiM division_iteration eq_refl(dec_clock u)v _ Body)). }
subst r.
destruct(YfGA u n flag N I Nr G Active)as(d&Degree&D).
destruct(YfG6(dec_clock u)v dst src qb d n a M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem& (fuel&New)).
refine(conj(conj(YI _ _ _ _ Body M)_)Mem).
unfold Ya in*;repeat split;try exact(YfGB v dst fuel New);match goal with|-FLOOKUP _ ?key=_=>rewrite(Ybg key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End QbC2.
Module QbC3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6V Qa6B Qa3c Qa67 Qa6T Qa6U Qa3a QbC2 QbC0 Qa6R QHE QNg QUi QaN QU QN QT QQ QNf QaC QaZ QkO QfR QfV QaD3 QM8 QaA.
Import extra.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfGD {F}(s:state 64 F)out:Prop:=Ya s(strlit "d")out/\forall key,In key YTM ->YfFl s key.
Local Definition YfGE key:=key=strlit "d" \/In key YTM.
Local Ltac array_name:=cbn[YTM map In];auto 8.
Local Definition YfGF key:bool:=existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::YTM).
Local Lemma YfGG key:YfGF key=false ->~YfGE key.
Proof.
intros Absent Member.
assert(Yes:YfGF key=true).
{ unfold YfGF;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply YfGG;vm_compute;reflexivity.
Local Lemma YfGH {F}(s t:state 64 F)out:YfGD s out -> (forall key,YfGE key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->YfGD t out.
Proof.
intros(D&Rooms)Same;split.
- unfold Ya in*;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base&Word&Room).
exists base;split;[|exact Room];unfold Ya in*;rewrite Same by(right;exact Member);exact Word.
Qed.
Local Lemma YfGI {F}(s u:state 64 F)out key value: ~YfGE key ->YfGD s out ->YfGD(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(YfGH s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.
Local Lemma YfGJ {F}(s t:state 64 F)out key: ~YfGE key ->YfGD t out ->YfGD(YcX s t key)out.
Proof.
intros Temp Slots;apply(YfGH t _ out Slots);intros k K.
cbn[YcX set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.
Local Example degree_decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YfGK {F} key src tail(s t:state 64 F)base r:mapped s ->Ya s src base ->Yb3N base ->resumes r ->evaluate(Yb3p key src tail,s)=(r,t) ->exists v en finish,YaVF s base v/\memory en=memory s/\mapped en/\ locals en=locals s|+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=YcX s finish key/\ (forall out,~YfGE key ->YfGD s out ->YfGD en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(YfG2 _ _ _ _ _ _ _ r Flow Run)as(vs&body&ls&rt&val&z&finish&Args&Lookup&Read&_&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(Yb3O s base Map Room)as Access.
pose proof(YaVC callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst(@YVf F _(Yt3 2) (Yh guestFn_fq_poly_deg)eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(YI _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(YfGI s z out key val Temp Locals).
Qed.
Local Lemma YfGL {F}(s t:state 64 F)r:evaluate(Yb3r,s)=(r,t) ->r=None/\t=s \/r=Some panSem.Break/\t=s \/~resumes r.
Proof.
unfold Yb3r;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];auto.
Qed.
Local Lemma YfGM {F}(s t:state 64 F)q a:code s=Yi ->Ya s(strlit "q")q ->Yb3N q ->scratchStart<=w2n a ->evaluate(Yb3j,s)=(None,t) ->locals t=locals s/\memory t a=memory s a.
Proof.
intros Code Q(_&Room&Align)Above Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as<-.
destruct(Y9D s z 416 q body ls rt val ltac:(vm_compute;reflexivity)eq_refl Code Look Align ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.
Local Lemma YfGN {F}(s t:state 64 F)out n a:mapped s ->YfGD s out ->Ya s(strlit "d1")(n2w n) ->n<13 ->YfG9 s ->scratchStart<=w2n a ->evaluate(YNp,s)=(None,t) ->YfGD t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(Ya5 _ _ _ _ Run)as(u&Div&Rot).
destruct Slots as(D&Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst&R0&Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src&R1&Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q&Q&Qroom).
pose proof(YfGC s u dst src q n a Map R0 R1 Q D1 Cap Index Dst(proj1(proj2 Qroom))Above Div)as Division.
pose proof(YfG8 s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp&Tmp&TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(YfFo u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _(YfFn u t Cu U Rot))(eq_trans Rotation Division)).
unfold Ya in*.
rewrite(Ybg(strlit "d")YajF eq_refl _ _ _ Rot Logic.I).
rewrite(Ybg(strlit "d") (While YT4 division_iteration)eq_refl _ _ _ Div Logic.I).
exact D.
Qed.
Local Lemma YfGO {F}(s t:state 64 F)out n a:mapped s ->YfGD s out ->Ya s(strlit "d1")(n2w n) ->n<13 ->YfG9 s ->scratchStart<=w2n a ->evaluate(Yb3f,s)=(None,t) ->YfGD t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(lead&v&_&Bind& ->).
set(with_lead:=set_var(strlit "lead")lead s)in*.
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&body&ls&rt&inv&z&finish&_&Lookup&Read&Tail& ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=Some([(strlit "a",YhN)],(Yh guestFn_fq_inv,YhN))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst(@YVf F _(Yt3 9) (Yh guestFn_fq_inv)inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(MapE:mapped en)by exact(YI _ _ _ _ Read Map).
assert(SlotsE:YfGD en out).
{ refine(YfGI with_lead z out(strlit "linv")inv _ _).
- missing_inverse_key.
- exact(YfGI s s out(strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:Ya en(strlit "d1")(n2w n)).
{ unfold en,with_lead,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:YfG9 en).
{ unfold YfG9,Ya in*;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(YfGN en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)as(Final&Rotate).
split.
- apply YfGJ;[missing_inverse_key|].
apply YfGJ;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Local Lemma YfGP {F}(s t:state 64 F)out n a:mapped s ->YfGD s out ->Ya s(strlit "d1")(n2w n) ->n<13 ->scratchStart<=w2n a ->evaluate(Yb3s,s)=(None,t) ->YfGD t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst&Dst&Room).
destruct(YfGK _ _ _ s t dst None Map Dst Room Logic.I Run)as(v&en&final&Degree&Mem&MapE&Locals&Tail& -> &SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(Ya5 _ _ _ _ Tail)as(u&Clear&Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q&Q&Qroom).
destruct(YfGM en u q a(proj1 MapE)Q Qroom Above Clear)as(Lu&Low).
assert(Counter:YfG9 u).
{ unfold YfG9,Ya;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> &_)|(d&D& -> &_)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:Ya u(strlit "d1")(n2w n)).
{ unfold Ya in*;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:YfGD u out).
{ apply(YfGH en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(YfGO u final out n a(YI _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done&Rest).
split;[apply YfGJ;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.
Theorem YfGQ {F}(s t:state 64 F)r out a:mapped s ->YfGD s out ->scratchStart<=w2n a ->evaluate(YGy,s)=(r,t) ->resumes r ->YfGD t out/\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base&Ptr&Room).
rewrite pass_scan_shape in Run.
destruct(YfGK _ _ _ s t base r Map Ptr Room Flow Run)as(v&en&finish&Degree&Mem&MapE&Locals&Tail& -> &SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:YfGD finish out/\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Yb3r,en))as[guard u]eqn:Guard.
destruct(YfGL en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(Ybgx Yb3s eq_refl _ _ Tail)).
- exact(False_rect _(Yb0W _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> &_)|(n&Cap& -> &_)].
+exact(False_rect _(Yb3t en en Word Guard)).
+exact(YfGP en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as<- <-;auto.
- destruct guard;[injection Tail as<- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final&Kept).
split;[apply YfGJ;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.
Theorem YfGR {F}(s t:state 64 F)out a:mapped s ->YfGD s out ->scratchStart<=w2n a ->evaluate(YPH,s)=(None,t) ->YfGD t out/\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall(u v:state 64 F)flag r,mapped u/\YfGD u out ->eval u Yazn=Some(ValWord flag) ->flag<>n2w 0 ->evaluate(YGy,dec_clock u)=(r,v) ->resumes r -> (mapped v/\YfGD v out) /\memory v a=memory u a).
{ intros u v flag r(M&Slots)_ _ Body Flow.
destruct(YfGQ(dec_clock u)v r out a M Slots Above Body Flow)as(Next&Mem).
exact(conj(conj(YI _ _ _ _ Body M)Next)Mem). }
destruct(YfG7 Yazn YGy(fun u=>mapped u/\YfGD u out)s t a Step(conj Map Locals)Run)as((_&Slots) &Keep);exact(conj Slots Keep).
Qed.
End QbC3.
Module QbC4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6R QHE QbC0 Qex Qci Qad Qbt QQ QU QN QT QaC.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma YfGS {F} key sh f args tail(s t:state 64 F)ret:evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->exists vs body ls rt v z finish,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\ t=YcX s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.
Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Definition YfGT {F}(s:state 64 F)hp i:Prop:=mapped s/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(Y4V hp i)) /\ Yt2(Y4V hp i) /\w2n(Y4V hp i)=w2n hp+416*i.
Local Lemma YfGU {F}(s t:state 64 F)hp i body ls rt val key:YfGT s hp i ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->let en:=set_var key val(set_locals(locals s)t)in val=ValWord(Y4V hp i) /\YfGT en hp(i+1) /\memory en=memory s.
Proof.
intros(Map&Ptr& (Low&High&Align) &Offset)Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(Yed _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(Yd8(set_locals ls(dec_clock s))t(n2w 416)val Code Arg Run)as(old&Old&Room&Fit&Value&Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as<-.
pose proof(Yb3P(Y4V hp i)Align High)as Next.
change(w2n(Yac(Y4V hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:Yac(Y4V hp i)(n2w 416)=Y4V hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,Yb3Q;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(YI _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Y4V hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+split;[rewrite<-Add,Next;lia|split;[rewrite<-Add;exact Fit|]].
rewrite<-Add;unfold Yac;apply aligned_align.
+rewrite<-Add,Next,Offset;lia.
Qed.
Local Lemma YfGV {F} names tail hp i(s t:state 64 F)ret:YfGT s hp i ->evaluate(Yb3T names tail,s)=(Some(panSem.Return ret),t) ->exists en finish:state 64 F,YfGT en hp(i+N.of_nat(length names)) /\ locals en=bind_arrays hp i names(locals s) /\memory en=memory s/\ evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(YfGS _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
destruct(YfGU s z hp i body ls rt val key Entry Lookup Alloc)as(-> &New&Same).
destruct(IH _ _ _ New Tail)as(en&finish&Cursor&Locals&Before&End&After).
exists en,finish;split.
+change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.
Theorem YfGW {F}(s t:state 64 F)ret out:mapped s ->YgZ s ->Ya s(strlit "d")out ->evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->exists en finish:state 64 F,mapped en/\(forall key,In key YTM ->YfFl en key) /\ Ya en(strlit "d")out/\memory en=memory s/\ evaluate(Yb3U,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp&Ptr&Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(YfGS _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&mark&z&last&Args&Lookup&Mark&Tail& ->).
injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 Map),YPK in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
unfold Yh in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Entry:YfGT start hp 0).
{ unfold YfGT,Y4V;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(YfGV YTM Yb3U hp 0 start last ret Entry Tail)as(en&finish& (MapE&_& (_&Upper&_) &Offset) &Locals&Before&End&After).
assert(Space:Yb3R hp).
{ destruct Bounds as(Low&_&Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _(conj _(conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx&Item).
exists(Y4V hp(N.of_nat idx));split.
+exact(Yb3W en hp _ Locals key idx Item).
+assert(I:(idx<length YTM)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(Yb3S hp(N.of_nat idx)Space ltac:(lia)).
- unfold Ya in*;rewrite Locals.
unfold start;cbn[YTM map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End QbC4.
Module QbC5.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qac Qa6R QbC0 QbC1 QbC3 Qa67 QbC4 Qci QQ QhB Qlc QG Qaw Qah Qaq Qk2 QaN QU QN QT Qc0 QaA Qf2 QdF QzX Qr8 QJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Example outer_is_euclid:YfFq=YPH.
Proof. reflexivity. Qed.
Local Example inverse_prefix_preserves_slots:forallb(fun k=>framed k YfFp)(strlit "d"::YTM)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_prefix_no_ret:no_return YfFp=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_outer_no_ret:no_return YPH=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_quiet:YeU(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_decl:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YfGX input ctxt initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=Yi.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.
Local Opaque Yi YfFp YfFr YPH.
Local Lemma YfGY {F}(s t:state 64 F)key:In key(strlit "d"::YTM) ->evaluate(YfFp,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(Ybg key YfFp(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member)_ _ _ Run Logic.I).
Qed.
Theorem YfGZ {F}(s t:state 64 F)ret out a:mapped s ->YgZ s ->Ya s(strlit "d")out ->w2n out+384<=scratchStart ->scratchStart<=w2n a ->evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(YfGW s t ret out Map Arena D Run)as(en&last&MapE&Rooms&Dx&Before&Tail&Mem).
rewrite YfFs,outer_is_euclid in Tail.
destruct(YdO _ _ _ _ _(fun u v w E=>no_return_sound(YfFp,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)as(mid&Prefix&LoopPost).
destruct(YdO _ _ _ _ _(fun u v w E=>no_return_sound(YPH,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)as(after&Loop&Post).
assert(Slots:YfGD mid out).
{ split.
- unfold Ya in*;rewrite(YfGY en mid(strlit "d") (or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base&Bound&Span).
exists base;split;[|exact Span].
unfold Ya in*;rewrite(YfGY en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(YI _ _ _ _ Prefix MapE).
destruct(YfGR mid after out a MapM Slots Above Loop)as((Da&Ra) &Kept).
assert(MapA:mapped after)by exact(YI _ _ _ _ Loop MapM).
pose proof(YfG1 YfFp en out a(or_introl eq_refl) (proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(YfG1 YfFr after out a(or_intror eq_refl) (proj1 MapA)Ra Da Dest Above(Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.
Theorem YfGa {F}(s:state 64 F)args body ls rt a:mapped s ->YgZ s ->scratchStart<=w2n a ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->YpO a s body ls.
Proof.
intros Map Arena Above Entry(dst&src&addr& -> &Addr&Fit)r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(YcD s t(strlit "fq12_inv")_ body ls rt r Code inverse_quiet Entry Run Flow)as(ret& ->).
destruct(YdG s(strlit "fq12_inv")[dst;src]body ls rt _ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w& -> &Actual&Dest).
rewrite Addr in Actual;injection Actual as<-.
exact(YfGZ(set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.
Local Example inverse_heap_mark:Qlc.heap_observer(Yh guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.
Theorem YfGb input ctxt initial k p s args body ls rt a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)p s ->YJ p(strlit "fq12_inv")args ->scratchStart<=w2n a ->code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->YpO a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(YfGX input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
pose proof(Qaw.Yaa _ _ _ Decls)as Base.
assert(Body:body=Yh guestFn_fq12_inv).
{ destruct(Dest)as(dst&src&addr& -> &_&_).
destruct(YdG s(strlit "fq12_inv")[dst;src]body ls rt _ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w&Exact&_).
exact Exact. }
subst body.
assert(Entered:reached QG.entry_call start(Yh guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(YbLg start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(YfGa s args _ ls rt a(path_mapped _ _ _ _ Map Visit)Cursor Above Entry Dest).
Qed.
End QbC5.
Module QVF.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR Qta Qcu Qag Qap QG QJ Qaq Qaf QN QT QY Qk2 Qca QaQ QaV Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:forallb(fun f=>memb f dispatch_cases)YeP1=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases f:Yqy f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yqy;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YsY _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev:YnL(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem YfGc input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yia ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeRV ev a ->let en:=set_locals ls(dec_clock caller)in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(Yia,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yia en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)as Preserve.
pose proof(YfEs en t r(Yjx a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 active_writer_table)Yia en p s Code Preserve At));exact Active. }
pose proof(YN Yia en Code p s At)as Cs.
pose proof(Qca.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YfF1 input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YfF5 input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YfF0 input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YfF2 input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(YfFk input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfGb input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YeS8 input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
Theorem YfGd input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yia ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a -> (w2n a<w2n ev \/w2n ev+280<=w2n a) ->let en:=set_locals ls(dec_clock caller)in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(Yia,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros D At Call Entry Active Fr Above Outside.
exact(YfGc input ctxt initial k site caller args ls rt ev a r t D At Call Entry Active Fr Above(or_introl Outside)).
Qed.
End QVF.
Module QbC6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaa QsK Qc0 QKJ Qta Qap Qrv QJ Qaf QN QT Qk2 QzW SiteTracker QcI Qs9 Qs1.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_handles_log(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_log se a&&ev_stores_avoid_handles_log se b|While _ b=>ev_stores_avoid_handles_log se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_log((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_log(srem key se)b|Store dst value=>match Ykr dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((24<=?w2n offset) && (w2n offset+8*count<=?88)) || ((96<=?w2n offset) && (w2n offset+8*count<=?112)) || ((120<=?w2n offset) && (w2n offset+8*count<=?136)) || ((144<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma YfGe {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_log se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_log se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_log]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YGS _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YHo(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YHo(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydhl se s _ key Shape);intros x Apart.
rewrite Yhx by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YGS se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma YfGf {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_log se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YfGe a u b t se' Ok Exact Edge).
Qed.
Theorem YfGg {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start(Store dst value)s ->Ykr dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=88) \/ (96<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=112) \/ (120<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=136) \/ (144<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YfGf root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_log]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydhe se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_log:forallb(fun item=>negb(Y30(fst item)) ||ev_stores_avoid_handles_log(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y30].
Local Lemma YfGh {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y30 f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _(Qs9.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QFE Q9l.
Theorem YfGi {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=88 \/off=136 \/off=112) ->Ykr e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YEF caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9U u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=88) \/ (96<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=112) \/ (120<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=136) \/ (144<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YOu body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YfGg body(set_locals ls(dec_clock caller))u(params f)e value offset v(YfGh caller f args body ls rt Code(YeR5 f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeR6 caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YfGg b(set_locals als(dec_clock s))u(params g)e value offset v(YfGh s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdI9;rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbC6.
Module QbC7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QKJ Qta Qap Qrv QJ QN QT Qk2 SiteTracker QcI Qs9 QzX QbI Qaq.
Open Scope N_scope.
Import Qays QFE.
  Import QQi QbC6.
  Definition YfGj(ev a:word 64) :=YeRV ev a \/(exists off, (off=88 \/off=136 \/off=112) /\ a=(ev+n2w off)%w).
Theorem YfGk {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->YfGj ev a ->Ykr e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeRW caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Old Offset Address Value).
- exact(YfGi caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem YfGl {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Ykr dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YJ site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->YpO a s pc ls0) ->YpO a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeR3 summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeR7 caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Ykr e)as[offset|]eqn:Place.
*exact(YfGk caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(Yk1 _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply Y1M.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QzX QG0 QBx Qayt Qr8 QdF Qf2 Qea Qap QbI QcI Qq3 SiteEm QJ QN QT.
Import QLB.
Local Example buffer_read_quiet:YeU(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfGm {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YAz f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->YpO a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeRY s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YAz in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeRJ s t f args body ls rt r Code Heap Entry Run a).
- apply(YHM s f args body ls rt a Code Entry).
exact(YeRT s f args body ls rt scratchStart rs(YsY _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YsY in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YHM s _ args body ls rt a Code Entry).
exact(Ydip s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YHM s _ args body ls rt a Code Entry).
exact(Ydiq s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(Ydis s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeRK s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YxH in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbC7.
Module QbC8.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf9 QzE QZE QBx Qk2 QEO QMt Qta Qv3 QFE QLB QLY QzX Qap QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBs QbC7.
Local Example batch1_call_check_lh:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)YAz)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_lh:YVp isW3(Qf9.bodyof b2R)b2S YAz=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable_lh r:In r closed ->Yqy r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YfGn input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGl isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _[]scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(Ydxc r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ydxb r Batch)).
- exact(Ydxd r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)YAz b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxe r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfGm s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YfGo input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site b2R args ->QJ.entry_call caller b2R args(Qf9.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->YpO a caller(Qf9.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yqy b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller b2R args(Qf9.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGl isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf9.bodyof b2R)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEt).
- exact(YfEu scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW3(Qf9.bodyof b2R)en b2S YAz b be p s f actual(proj1 Map)batch4_call_check_lh At Called Summary)as Standard.
pose proof(YEF caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEv scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfGm s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbC8.
Module QbC9.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QDd Qf9 QBx Qk2 QMt Qta Qv3 QFE QLB QLY QzX Qap QbBt QzW Qca Qav QY QdF QG QJ Qaq Qaf QN QT QaQ Qrv Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBu QbC7 QbC8.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:forallb(YaD byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper_lh f:=YAz f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable_lh r:In r closed2 ->Yqy r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem YfGp input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGl isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydy0 r Batch)).
- exact(Ydy2 r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)signature_helper_lh b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydy3 r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfGm s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YHM s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Ykr de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf9.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YfGk caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply Y1M.
pose proof(YdyN r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(YeI _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaR _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcD s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yjx a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yjx a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfF4 input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yjx a(memory s a))Fits Own).
Qed.
End QbC9.
Module QbCA.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzE Qf9 QBx Qk2 QMt Qta Qv3 ShaEffect RmdEffect QdF QFE QKJ QLB QLY QzX Qap QG QJ Qaq Qaf QN QT Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBr QbC7 QbC8 QbC9.
Local Definition omitted3_lh:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:forallb(fun f=>YAz f||memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_lh:forallb(fun r=>forallb(fun f=>YeRZ isW3(Qf9.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases_lh f:isW3 f=true ->YAz f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YsY in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YsY;exact Other.
- apply YsY in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->Yqy r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfGq input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfGl isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydi1 isW3 wreq3 spT3 _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQb r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQd r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQe r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfGm s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeS6 r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeS7 r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YeRb isW3(Qf9.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbCA.
Module QbCB.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8x Qf9 QzE Qk2 QIq QbBy Qta QFE QKJ QLB QLY Qr8 QzX Qap QG QJ Qaq Qaf QN QT QY Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBz QbC7 QbC8 QbC9 QbCA.
Local Definition pairing_helper_lh f:=YAz f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:forallb(fun r=>YVp isWB(Qf9.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable_lh r:In r closed5 ->Yqy r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition YfGr {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->YpO a s body ls.
Theorem YfGs input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf9.bodyof r)en p s ->YJ p(strlit "fq12_inv")actual ->YfGr s actual body als art a) ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YO3 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFi input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf9.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YfGl isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(YfEw r Batch)Room(okH5 _ _)(sok5 _)(YfEx)).
- exact(YfEy r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isWB(Qf9.bodyof r)en nSB pairing_helper_lh b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEz r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YfGm s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFj input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfEz r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(YdG s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbCB.
Module QbCC.
Import QQi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QFt QJ0 Qf9 Qk2 QIS LinRel QFE QKJ QLB QLY Qr8 QzX Qap QG0 QdF Qf2 QvF QMt QAe QEr QJ Qaq Qaf QN QT QG Qq3 SiteEm Qta QU Qv3.
Open Scope N_scope.
Local Opaque evaluate.
Import QBR QbC7 QbC8 QbC9 QbCA QbCB.
Local Definition modular_helpers_lh f:=YeRG f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:YVp isWR(Qf9.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable_lh:Yqy mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl_lh:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:YeU(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YWa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQu vs j 1%Z[]len AtL),YeQt in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YSd _ _ Shape).
Qed.
Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(YdG s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbfE(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.
Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
refine(YcOs(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.
Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)as(total&_&_&Length).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)as(off&_&_&Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet_lh Enter Run Flow)as(ret& ->).
pose proof scratch_word_lh as Narrow.
destruct(YbVt(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition YfGt(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition YfGu {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YfGt vs scratchStart ->YpO a s body ls.
Theorem YfGv input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site mR args ->QJ.entry_call caller mR args(Qf9.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a -> @YfGu HostMemory.HostMemory a ->YpO a caller(Qf9.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable_lh Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
refine(YfGl isWR caller mR args _ ls rt ev a Code modular_portable_lh Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf9.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQq)retsR_sound rrelR_sound).
- exact(YeQr scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YWD isWR(Qf9.bodyof mR)en rS modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQs scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeRJ s out f actual bd als art r Cs Heap Enter Run a).
+apply YsY in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YEF caller mR args _ ls rt ev Code modular_portable_lh Entry Active _ _ AtSite)as Current.
exact(YfGm s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQv scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbCC.
Module QbCD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaQ QsR Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qrv SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 QsR.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qk2 Qy9 LinDom LinRel QIS.
Import QOr Qca QOj QOG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Lemma YfGw:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma division_lookup(q r u m v n un vn:panSem.v 64)body ls rt:lookup_code Yi(strlit "bn_divmnu")[q;r;u;m;v;n;un;vn]=Some(body,(ls,rt)) ->body=Y1f/\ ls=(FEMPTY|+ (strlit "q",q) |+ (strlit "r",r) |+ (strlit "u",u) |+ (strlit "m",m) |+ (strlit "v",v) |+ (strlit "n",n) |+ (strlit "un",un) |+ (strlit "vn",vn)).
Proof. unfold lookup_code;rewrite YfGw;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
  Theorem YfGx {F}(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) -> (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->YeQU en H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck&Na&No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach Y1f en(DecCall y sh(strlit "alloc")args tl)s0 ->scratchStart<=H/\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YeQW in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach Y1f en p s0 ->okG H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:okR H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-.
+rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);exists(8*Z.of_N(w2n m))%Z;split;[exact(YePa en 8(lx vm)_(YePk en vm m Lm))|lia].
+rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(YePa en 8(lx vn')_(YePk en vn' n Ln))|lia].
+rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);exists(8+8*Z.of_N(w2n m))%Z;split; [exact(YePZ en(lconst 8)(lscale 8(lx vm))_ _(YePj en 8)(YePa en 8(lx vm)_(YePk en vm m Lm)))|lia].
+rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(YePa en 8(lx vn')_(YePk en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(Y1H en(lx vn')(lx vm)_ _(YePk en vn' n Ln)(YePk en vm m Lm))|lia].
+exists(1-Z.of_N(w2n n))%Z;split;[exact(Y1H en(lconst 1)(lx vn')_ _(YePj en 1)(YePk en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(chkL_sound(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H Y1f en C Hd HA HG(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I)) [] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)as(se&env&lr&ix&ie&A&O&ORs&Oi&Is&So).
assert(K:Ykr de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YeQX]in X;destruct(Ykr de);[discriminate X|reflexivity]. }
exact(storeL_site(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
  Theorem YfGy {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):code s=Yi ->H<=w2n a ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 -> (forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) -> (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs&Args&Look&_)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as<-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:YeQU en(w2n a)).
{ apply(YfGx en(w2n a)q r m n un vn Ce(w2n_lt a));try reflexivity;try assumption;intros p E;[pose proof(Bq p E)|pose proof(Br p E)|pose proof(Bun p E)|pose proof(Bvn p E)];lia. }
exact(YeQV en t a res Ce Bd Run).
Qed.
End QbCD.
Module QlX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QBR QbCD QFt QJ0 Qk2 LinRel QFE QKJ QLB Qap QEr QJ QT Qq3 SiteEm.
Open Scope N_scope.
  Theorem Y5R {F}(a:word 64):scratchStart<=w2n a ->@modular_division_memory_frame F a.
Proof.
intros Above s args vs body ls rt Code Entry Ops Room.
destruct Room as(q&r&u&m&v&n&un&vn& -> &Nm&N1&M4&Bq&Br&Bun&Bvn).
intros res t Run _.
exact(YfGy a s args body ls rt q r u m v n un vn scratchStart Code Above Entry Ops Nm N1 M4 Bq Br Bun Bvn res t Run).
Qed.
  End QlX.
Module QbCE.
Import QQi.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x QbBr QbBs QbBu QbBz QbC5 QBR Qta Qcu Qag Qap QG QJ Qaq Qaf QN QT QY Qk2 Qca QaQ QaV Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Import QVF QbC7 QbC8 QbC9 QbCA QbCB QbCC.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:forallb(fun f=>memb f dispatch_cases_lh)YeP1=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases_lh f:Yqy f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yqy;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YsY _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev_lh:YnL(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code_lh input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem YfGz input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yia ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfGj ev a ->let en:=set_locals ls(dec_clock caller)in @YfGu HostMemory.HostMemory a ->evaluate(Yia,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yia en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)as Preserve.
pose proof(YfEs en t r(Yjx a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 active_writer_table)Yia en p s Code Preserve At));exact Active. }
pose proof(YN Yia en Code p s At)as Cs.
pose proof(Qca.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YfGn input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YfGp input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YfGq input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YfGo input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(YfGs input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfGb input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YfGv input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
Import QlX Qaa.
  Theorem YfH0 input ctxt initial k site caller args ls rt ev off r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yia ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->(off=88 \/off=136) ->let en:=set_locals ls(dec_clock caller)in evaluate(Yia,en)=(r,t) ->Yah r ->memory t(ev+n2w off)%w=memory caller(ev+n2w off)%w.
Proof.
intros D Visit Here Entry Active Record Off en Run Flow.
assert(Above:scratchStart<=w2n(ev+n2w off)%w).
{ pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yq by(destruct Off as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Wide:off=88 \/off=136 \/off=112)by tauto.
exact(YfGz input ctxt initial k site caller args ls rt ev _ r t D Visit Here Entry Active Record Above(or_intror(ex_intro _ off(conj Wide eq_refl))) (Y5R _ Above)Run Flow).
Qed.
End QbCE.
Module QbCF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaa QsK Qc0 QKJ Qta Qap Qrv QJ Qaf QN QT Qk2 QzW SiteTracker QcI Qs9 Qs1.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_buffers(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_buffers se a&&ev_stores_avoid_buffers se b|While _ b=>ev_stores_avoid_buffers se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_buffers((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_buffers(srem key se)b|Store dst value=>match Ykr dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?8) || ((48<=?w2n offset) && (w2n offset+8*count<=?168)) || ((184<=?w2n offset) && (w2n offset+8*count<=?232)) || ((240<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma YfH1 {F} p(s:state 64 F)q u se:ev_stores_avoid_buffers se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_buffers se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_buffers]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YGS _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YHo(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YHo(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Ydhl se s _ key Shape);intros x Apart.
rewrite Yhx by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YGS se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma YfH2 {F} root(start s:state 64 F)se p:ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_buffers se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YfH1 a u b t se' Ok Exact Edge).
Qed.
Theorem YfH3 {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start(Store dst value)s ->Ykr dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YfH2 root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_buffers]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydhe se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_buffer_table:forallb(fun item=>negb(Y30(fst item)) ||ev_stores_avoid_buffers(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y30].
Local Lemma YfH4 {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y30 f=true ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _(Qs9.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.
Import QFE Q9l.
Theorem YfH5 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->(off=24 \/off=32 \/off=40) ->Ykr e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YEF caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9U u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/ (48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/ (184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/ (240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YOu body(set_locals ls(dec_clock caller))_ _ Visit)as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YfH3 body(set_locals ls(dec_clock caller))u(params f)e value offset v(YfH4 caller f args body ls rt Code(YeR5 f Name)Entry) (entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YN body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeR6 caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(YfH3 b(set_locals als(dec_clock s))u(params g)e value offset v(YfH4 s g actual b als art Cs Reach Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdI9;rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbCF.
Module QbCG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QKJ Qta Qap Qrv QJ QN QT Qk2 SiteTracker QcI Qs9 QzX QbI Qaq.
Open Scope N_scope.
Import QbCF QFE.
  Definition YfH6(ev a:word 64) := (w2n a<w2n ev \/w2n ev+280<=w2n a) \/ (exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).
Theorem YfH7 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->YfH6 ev a ->Ykr e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Away|(i&Off& ->)]Offset Address Value.
- exact(YeR9 caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Away Offset Address Value).
- exact(YfH5 caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem YfH8 {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->Yqy f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Ykr dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YJ site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->YpO a s pc ls0) ->YpO a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeR3 summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeR7 caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Ykr e)as[offset|]eqn:Place.
*exact(YfH7 caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(Yk1 _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply Y1M.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QzX QG0 QBx Qayt Qr8 QdF Qf2 Qea Qap QbI QcI Qq3 SiteEm QJ QN QT.
Import QLB.
Local Example buffer_read_quiet:YeU(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YfH9 {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YAz f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->YpO a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Beyond|(off&Handle& ->)].
{ exact(YeRU s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YAz in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeRJ s t f args body ls rt r Code Heap Entry Run a).
- apply(YHM s f args body ls rt a Code Entry).
exact(YeRT s f args body ls rt scratchStart rs(YsY _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply YsY in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YHM s _ args body ls rt a Code Entry).
exact(Ydip s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YHM s _ args body ls rt a Code Entry).
exact(Ydiq s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(Ydis s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeRK s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YxH in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbCG.
Module QbCH.
Import QbCG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QFt QJ0 Qf9 Qk2 QIS LinRel QFE QKJ QLB QLY Qr8 QzX Qap QG0 QdF Qf2 QvF QMt QAe QEr QJ Qaq Qaf QN QT QG Qq3 SiteEm Qta QU Qv3.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition modular_helpers f:=YeRG f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:YVp isWR(Qf9.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable:Yqy mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:YeU(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma evaluated_nth {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma relative_argument_room {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YWa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQu vs j 1%Z[]len AtL),YeQt in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma mapped_argument_length {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma entered_values_length {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YSd _ _ Shape).
Qed.
Local Lemma entered_arguments_length {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(YdG s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbfE(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof Yq3;lia)ltac:(lia)).
Qed.
Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(YdG s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YHM s _ _ _ ls rt a Code Enter).
refine(YcOs(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof Yq3;lia.
- lia.
Qed.
Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YWa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->YpO a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)as(total&_&_&Length).
destruct(YdG s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)as(off&_&_&Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcD s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet Enter Run Flow)as(ret& ->).
pose proof Yq3 as Narrow.
destruct(YbVt(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition modexp_division_room(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition modular_division_memory_frame {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->modexp_division_room vs scratchStart ->YpO a s body ls.
Theorem YfHA input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site mR args ->QJ.entry_call caller mR args(Qf9.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a -> @modular_division_memory_frame HostMemory.HostMemory a ->YpO a caller(Qf9.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof Yq3;lia).
refine(YfH8 isWR caller mR args _ ls rt ev a Code modular_portable Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf9.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQq)retsR_sound rrelR_sound).
- exact(YeQr scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ en Code _ _ AtSite)as Cs.
pose proof(YWD isWR(Qf9.bodyof mR)en rS modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQs scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeRJ s out f actual bd als art r Cs Heap Enter Run a).
+apply YsY in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YEF caller mR args _ ls rt ev Code modular_portable Entry Active _ _ AtSite)as Current.
exact(YfH9 s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQv scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbCH.
Module QbCI.
Import Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBM Qil QjF QdI QG Qaf QJ SiteTracker Qj9 Qag QY QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import Qafr Qaj Qab QaG Qil QbBk Qdc QaS.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Import QbBn QbBm QfB Q4N QwM QQ QIv QKh QXv QbBq QVF QbCE QZ Qaa.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YfHB {F}(s t:state 64 F)p r a:YcG s p r ->(forall b,YeP s p b ->memory t b=memory s b) ->YeP t p a ->YeP s p a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)Keep A.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(K136:Yl t p 136=Yl s p 136)by(unfold Yl;apply Keep;left;exists tab;split;[exact P136|right;left;reflexivity]).
assert(Bd:forall b,YTO s tab b ->memory t b=memory s b)by(intros b B;apply Keep;left;exists tab;split;[exact P136|right;right;exact B]).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite K136,P136 in T';injection T' as<-.
left;exists tab;split;[exact P136|exact(proj1(Yf8g s t tab p Room Bd a)D)].
- destruct Own as(l' &data&count&c&L88&_).
assert(K88:Yl t p 88=Yl s p 88)by(unfold Yl;apply Keep;left;exists tab;split;[exact P136|left;reflexivity]).
rewrite K88,L88 in L;injection L as<-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.
  Lemma YfHC {F}(s t:state 64 F)p r a:YcG s p r ->(forall tab,Yl s p 136=panSem.Word tab ->forall b,Yzu s tab p b ->memory t b=memory s b) ->YeP t p a ->YeP s p a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)Keep A.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
specialize(Keep tab P136).
assert(K136:Yl t p 136=Yl s p 136)by(unfold Yl;apply Keep;right;left;reflexivity).
assert(Bd:forall b,YTO s tab b ->memory t b=memory s b)by(intros b B;apply Keep;right;right;exact B).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite K136,P136 in T';injection T' as<-.
left;exists tab;split;[exact P136|exact(proj1(Yf8g s t tab p Room Bd a)D)].
- destruct Own as(l' &data&count&c&L88&_).
assert(K88:Yl t p 88=Yl s p 88)by(unfold Yl;apply Keep;left;reflexivity).
rewrite K88,L88 in L;injection L as<-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.
Import QJ QY Qag Qj9 QdI QAP QjF Qac Qaf Qf2 Qf5 QbCH QPQ QaG QG QlX Qca QaV QQ Qaa Qae Qad.
  Definition YfHD {F}(p:state 64 F)ev rec(x:state 64 F):=YcG x ev rec/\(forall a,YeP x ev a ->YeP p ev a) /\ memory x(ev+n2w 8)%w=memory p(ev+n2w 8)%w/\memory x(ev+n2w 232)%w=memory p(ev+n2w 232)%w/\ memory x(ev+n2w 88)%w=memory p(ev+n2w 88)%w.
Lemma YfHE {F}(p x y:state 64 F)ev rec:Yx y=Yx x ->mapped x ->mapped y ->YfHD p ev rec x ->YfHD p ev rec y.
Proof.
intros E Mx My(Pk&Ow&K8&K232&K88).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split;[|split;[|split;[|split]]].
- apply(YoF x y ev rec Pk(YCh x y Mx My));[intros low L;unfold YaJ in*;rewrite Gl;exact L|intros a _;rewrite Mem;reflexivity].
- intros a A;apply Ow;exact(YfHB x y ev rec a Pk ltac:(intros b _;rewrite Mem;reflexivity)A).
- rewrite Mem;exact K8.
- rewrite Mem;exact K232.
- rewrite Mem;exact K88.
Qed.
Lemma q_step {F}(p u t:state 64 F)ev rec:YfHD p ev rec u ->mapped u ->mapped t -> (forall low,YaJ low(globals u) ->YaJ low(globals t)) -> (forall a,YeP u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->memory t a=memory u a) ->YfHD p ev rec t.
Proof.
intros(Pk&Ow&K8&K232&K88)Mu Mt Mono Keep.
assert(O88:YeP u ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[|split;[|split]]].
- exact(YoF u t ev rec Pk(YCh u t Mu Mt)Mono(fun b B=>Keep b(or_introl B))).
- intros a A;apply Ow;exact(YfHB u t ev rec a Pk(fun b B=>Keep b(or_introl B))A).
- rewrite(Keep _(or_intror(or_introl eq_refl)));exact K8.
- rewrite(Keep _(or_intror(or_intror eq_refl)));exact K232.
- rewrite(Keep _(or_introl O88));exact K88.
Qed.
Lemma Y5T f:YIC f=true ->f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log".
Proof.
unfold YIC,YbNL;cbn[existsb];intros H;rewrite !orb_true_iff in H.
destruct H as[H|[H|[H|H]]];try discriminate H;apply bool_decide_spec in H;tauto.
Qed.
Local Example writer_bodies:bodyof(strlit "run_precompile")=Yia/\ bodyof(strlit "emit_transfer_log")=Yh guestFn_emit_transfer_log/\YeU(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
  Theorem YfHF input ctxt s0 k p z rr ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcG p ev rec -> (forall a,YeP p ev a ->scratchStart<=w2n a) -> (forall a,YeP p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall a,YeP p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS p a) ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YfHD p ev rec z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(YfEr _ z(YI _ _ _ _ Run Mp)).
apply(YfEo p z _ 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E L;exact(YfEq _ u t E L).
- intros y E My;apply(YfHE p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YN _ _ Cp _ _ At)as Cu.
pose proof(YfEr _ u Mu Pu)as Qu.
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u body en).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YI _ _ _ _ Ex Men)as Mt.
apply(YfHE p t y ev rec E Mt My).
pose proof(eq_trans(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaJ low(globals u) ->YaJ low(globals t))by(intros low L;exact(Y1W u t f args body ls rt r low Cu(Y5T f Wr)Enter L Ex Fl)).
destruct Qu as(Pk&Ow&K8&K232&K88).
assert(Sub:forall a,YeP u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YeP p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
destruct(Y5T f Wr)as[->|[->| ->]].
+apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@QlX.Y5R HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
*destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(YfH0 input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(YfH0 input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YfGc input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
*refine(YfGc input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl); [rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
*refine(YfGc input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl); [rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+pose proof(YsZ u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(YjH(_,en)(YN _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yn u hp/\w2n hp<=w2n Yy)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp&H&Hi).
assert(Pen:YcG en ev rec)by(apply(YoF u en ev rec Pk eq_refl);[intros low L;exact L|intros;reflexivity]).
assert(Sen:forall a,YeP en ev a ->scratchStart<=w2n a)by(intros a A;exact(Scr a(Ow a(YfHB u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split;[|split;[|split;[|split]]].
*exact(YfER input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
*intros a A;apply Ow;apply(YfHC u t ev rec a Pk);[|exact A].
intros tab T b B;exact(YfEV input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
*rewrite(YfET input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
*rewrite(YfET input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
*rewrite(YfET input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
Qed.
End QbCI.
Module QbCJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaj Qdg Qdx QZJ Qap QJ QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QbF.
Import QaH Qgk QyN QJ Qad7 Qaj QiK QfB QwM Q4N Qce QbH Qe3 Qfd Qav Qdg Qil QbCI QaS.
Local Example prepare_heap_checks:check_marks[]Ya4=true/\Yg8 Ya4=true/\ excludes_site Ynb Yno Ya4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YfHG {F}(x y:state 64 F)ev rec:Yx y=Yx x ->mapped x ->mapped y ->YcG x ev rec ->YcG y ev rec/\(forall a,YeP y ev a ->YeP x ev a).
Proof.
intros E Mx My Pk.
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
assert(Keep:forall a,YeP x ev a ->memory y a=memory x a)by(intros a _;rewrite Mem;reflexivity).
split;[|intros a A;exact(YfHB x y ev rec a Pk Keep A)].
apply(YoF x y ev rec Pk(YCh x y Mx My));[intros low L;unfold YaJ in*;rewrite Gl;exact L|exact Keep].
Qed.
  End QbCJ.
Module Qey.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QiN QeR QQ Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbi Qbm Qa0 Qa9 QaR QaT QqA QeR Qau QaJ.
Open Scope N_scope.
  Theorem YfHH {F}(s:state 64 F)bs tx msg fence first owns p len:Y7 s bs tx msg fence first owns ->owns p len ->w2n msg+176<=w2n p ->exists hp old fresh warm,Yn s hp/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\ (forall r,List.In r((old++fresh)++warm) ->Ybl s hp r) /\ forall a,Yi1 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n p \/w2n p+len<=w2n a.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Own Above.
exists h,old,fresh,warm;split;[exact H|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[intros r I;exact(proj1(proj1 Gr r I))|]]]]].
intros a[B|[T|[Msg|(r&b&n&I&Seg&Cell)]]];unfold YD in*;try(left;lia).
pose proof(proj2(proj1 Gr r I)p len b n Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia.
Qed.
Import Qmi QbB1 QUO QE1 Q6u.
Import Parameters.
  Definition Ycx {F}(s:state 64 F)bs tx msg fence first(frames:list(word 64*word 64)):=exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeY s p b len ->owns b len/\w2n msg+176<=w2n b.
  Theorem YfHI {F}(u:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall tab,Yl u parent 136=panSem.Word tab ->forall keys nodes ord cap size stride,YnX u tab keys nodes ord cap size stride ->forall ns,Yl u tab 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->YOJ u tab stride a.
Proof.
intros(owns&Rt&Res)In Lay tab P136 keys nodes ord cap size stride R ns N40 Heap a A.
refine(Yf9Y u tab keys nodes ord cap size stride a R _ ns N40 Heap).
intros k o c K O C Small KO.
assert(Seg:YeY u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact P136|split;[exact K|split;[exact N40|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct(Res parent previous In _ _ Seg)as(Own&Above).
destruct(YfHH u bs tx msg fence first owns k _ Rt Own Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
destruct Lay as((Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd) &_).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Yif u hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Yif u hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Yif u hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
destruct(Apart a A);[left|right];lia.
Qed.
Import QtL FrameIterationWork QfB Qbv Qae Qad.
  Import QwM.
  Lemma YfHJ {F}(s:state 64 F)p b len: (forall a,YeP s p a ->scratchStart<=w2n a) ->YeY s p b len ->False.
Proof.
intros Scr(tab&keys&nodes&ord&cap&P136&K&N&O&C&Small&Heap&_).
assert(Own:YeP s p nodes).
{ left;exists tab;split;[exact P136|right;right;right;exists nodes,cap;repeat split;auto;lia]. }
pose proof(Scr nodes Own);lia.
Qed.
  Lemma YfHK {F}(s:state 64 F)bs tx msg fence first owns ev rec:Y7 s bs tx msg fence first owns ->(forall a,YeP s ev a ->scratchStart<=w2n a) ->Ycx s bs tx msg fence first[(ev,rec)].
Proof.
intros Rt Scr;exists owns;split;[exact Rt|].
intros p r[E|[]]b len Seg;injection E as E1 E2;subst p r;exfalso;exact(YfHJ s ev b len Scr Seg).
Qed.
Import QaD QoL.
  Import Qnc QfB QpW Qaa.
  Theorem YfHL {F}(s t:state 64 F)bs tx msg fence first frames:Ycx s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YcG s p r) ->memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) -> (forall p r,List.In(p,r)frames ->forall a,YeP s p a ->memory t a=memory s a) ->Ycx t bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res)Full Dom Be Keys Low Keep.
exists owns;split;[exact(Yji s t bs tx msg fence first owns Rt Dom Be Keys Low)|].
intros p r I b len(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
apply(Res p r I).
destruct(Full p r I)as(tab0&keys0&nodes0&ord0&cap0&size0&stride0&P136&_&Order&_).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
pose proof(Keep p r I)as Kp.
assert(A136:YeP s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yl t p 136=Yl s p 136)by(unfold Yl;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hd:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i).
{ intros i Li;unfold Yl;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite<-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.
Import Qgb Qae Qad Qap.
  Lemma YfHM {F}(s t:state 64 F)(hp sp:word 64)(frames:list(word 64*word 64)):Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YcG s p r/\YH p/\w2n sp<=w2n r+104) -> (forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->forall p r,List.In(p,r)frames ->forall a,YeP s p a ->memory t a=memory s a.
Proof.
intros Hp Lim Frames Low High p r I a A.
destruct(Frames p r I)as(Pk&Fr&Sp).
change(w2n Yy)with scratchStart in Lim.
destruct(Yf8p s p r hp(YfC s p r Pk)Hp Fr a A)as[B|B];[apply Low;lia|apply High;lia].
Qed.
  Theorem YfHN {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:Ycx s bs tx msg fence first frames ->Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YcG s p r/\YH p/\w2n sp<=w2n r+104) ->memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->Ycx t bs tx msg fence first frames.
Proof.
intros C Hp Lim Frames Dom Be Keys Low High.
apply(YfHL s t bs tx msg fence first frames C(fun p r I=>proj1(Frames p r I))Dom Be Keys);[intros a A;apply Low;lia|].
exact(YfHM s t hp sp frames Hp Lim Frames Low High).
Qed.
Import Qj1 Qg5 Qar Qa4 Qbv QbQ QU QT Qc8.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_open))Yzh=true.
Proof. vm_compute;reflexivity. Qed.
  Import Qnk Qhw Quw Q4N Qaj QJ.
  Import QbB4 QfP QgH Qh6 QA9 QdX QdI QaV QQ QbCJ Qk1 Qag Qcu QbP.
Local Example handler_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Definition YFL {F}(x:state 64 F)bs tx msg fence first frames:=Ycx x bs tx msg fence first frames/\forall p r,List.In(p,r)frames ->YcG x p r.
    Lemma YfHO {F}(s:state 64 F)bs tx msg fence first frames child rec:Ycx s bs tx msg fence first frames ->(forall a,YeP s child a ->scratchStart<=w2n a) ->Ycx s bs tx msg fence first((child,rec)::frames).
Proof.
intros(owns&Rt&Res)Scr;exists owns;split;[exact Rt|].
intros p r[E|I]b len Seg;[injection E as E1 E2;subst p r;exfalso;exact(YfHJ s child b len Scr Seg)|exact(Res p r I b len Seg)].
Qed.
Import Qzh Qby.
  Lemma YfHP {F}(s t:state 64 F)p r b len:YcG s p r ->(forall a,YeP s p a ->memory t a=memory s a) ->YeY t p b len ->YeY s p b len.
Proof.
intros Pk Kp(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
destruct Pk as(tab0&keys0&nodes0&ord0&cap0&size0&stride0&P136&_&Order&_).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(A136:YeP s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yl t p 136=Yl s p 136)by(unfold Yl;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hd:forall i,i<88 ->Yl t tab0 i=Yl s tab0 i).
{ intros i Li;unfold Yl;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite<-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.
  Theorem YfHQ {F}(s t:state 64 F)bs tx msg fence first hp top frames:Ycx s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YcG s p r) ->table_heap_frame s t hp top -> (forall p r,List.In(p,r)frames ->forall a,YeP s p a ->memory t a=memory s a) ->Ycx t bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res)Full[H Top Al Size BG TG Dom Byte Older]Keep.
exists owns;split;[exact(YHm s t bs tx msg fence first hp top owns Rt H Top Al Size BG TG Dom Byte Older)|].
intros p r I b len Seg;exact(Res p r I b len(YfHP s t p r b len(Full p r I)(Keep p r I)Seg)).
Qed.
Import QbBH QbBG QbP.
  Theorem YfHR {F}(en t:state 64 F)hp ret bs tx msg fence first frames:mapped en ->YiN en(strlit "vm_system_address") ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YfAx en ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->YFL en bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YH p) -> (forall p r,List.In(p,r)frames ->forall a,YeP en p a ->w2n r+104<=w2n a ->memory t a=memory en a) ->YFL t bs tx msg fence first frames.
Proof.
intros M Sys H Al Max Layout Run(C&Full)Frs High.
pose proof(YfAy en t hp ret M Sys H Max Layout Run)as Older.
destruct(YfAw en t _ hp ret ltac:(left;reflexivity)M H Al Max Run Older)as(top&Th&_&_).
assert(Keep:forall p r,List.In(p,r)frames ->forall a,YeP en p a ->memory t a=memory en a).
{ intros p r I a A;destruct(Yf8p en p r hp(YfC en p r(Full p r I))H(Frs p r I)a A)as[B|B]; [exact(Older a B)|exact(High p r I a A B)]. }
split;[exact(YfHQ en t bs tx msg fence first hp top frames C Full Th Keep)|].
destruct Th as[H0 Top Al2 Size BG TG Dom Byte Ow].
pose proof(YI _ _ _ _ Run M)as Mt.
intros p r I;apply(YoF en t p r(Full p r I)(YCh en t M Mt));[|exact(Keep p r I)].
intros low(h&Hh&L);exists top;unfold Yn in H,H0;rewrite H in Hh;injection Hh as<-;split;[exact Top|lia].
Qed.
  Theorem YfHS {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:YFL s bs tx msg fence first frames ->mapped s ->mapped t ->Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YH p/\w2n sp<=w2n r+104) ->be t=be s ->(forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->YFL t bs tx msg fence first frames.
Proof.
intros(C&Full)Ms Mt Hp Lim Frs Be Keys Low High.
assert(Frames:forall p r,List.In(p,r)frames ->YcG s p r/\YH p/\w2n sp<=w2n r+104)by(intros p r I;exact(conj(Full p r I)(Frs p r I))).
pose proof(YfHM s t hp sp frames Hp Lim Frames Low High)as Keep.
split;[exact(YfHN s t bs tx msg fence first hp sp frames C Hp Lim Frames(YCh s t Ms Mt)Be Keys Low High)|].
intros p r I;apply(YoF s t p r(Full p r I)(YCh s t Ms Mt));[|exact(Keep p r I)].
intros low(h&H&L);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(left;reflexivity));exact(conj H L).
Qed.
  Theorem YfHT {F}(s t:state 64 F)parent kind msg hp fp sp len gas bank ret bs tx msgR fence first frames:mapped s ->empty_word s ->YaH s hp fp sp ->YbD hp fp sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->YFL s bs tx msgR fence first frames -> (forall p r,List.In(p,r)frames ->YH p/\w2n sp<=w2n r+104) ->YFL t bs tx msgR fence first frames.
Proof.
intros M Em Ar Ord Place Room L120 Lr L40 L48 Ev Cont K Ms Run C Frames.
assert(Lt:w2n(load_table(memory s)msg 120)+63<dimword 64)by(unfold load_table;unfold Yl in L120;rewrite L120;exact Lr).
destruct(YXu s t parent kind msg hp fp sp ret M Em Ar Ord Place Room Lt Ev Cont K Ms Run)as(_&Low&_).
pose proof Ar as(Hp&Fp&Sp).
pose proof Ord as(_&HpLim&_&FS&_).
destruct(YVJ s t parent kind msg fp sp len gas bank ret M Ev Cont K Ms Fp Sp FS Place Room L120 Lr L40 L48 Run)as(child&Far&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Keys:forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k H;pose proof open_registered_keys as Checked;rewrite forallb_forall in Checked.
exact(YbU k _(YbM k 5)_(Checked k H)s t _(proj1 M)Run). }
exact(YfHS s t bs tx msgR fence first hp sp frames C M(YI _ _ _ _ Run M)Hp ltac:(change(w2n Yy)with scratchStart;lia)Frames Be Keys Low(Far Em)).
Qed.
Theorem YfHU {F} root(start s t:state 64 F)rec ret bs tx msg fence first(hp:word 64)frames:reached root start YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n rec ->w2n rec+104<dimword 64 ->YFL s bs tx msg fence first frames ->Yn s hp ->w2n hp<=w2n Yy -> (forall p r,List.In(p,r)frames ->YH p/\w2n rec+104<=w2n r+104) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\ globals entry=globals s/\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final/\ YFL entry bs tx msg fence first frames.
Proof.
intros Path Map Rec Keys Run Lo Room C Hp Lim Frames.
destruct(YdAO root start s t rec ret Path Map Rec Keys Run)as(entry&final&out&Re&Me&G&_&_&Keep&Body&End).
exists entry,final,out;split;[exact Re|split;[exact Me|split;[exact G|split;[exact Keep|split;[exact Body|split;[exact End|]]]]]].
assert(Out:forall a,(w2n a<scratchStart \/w2n rec+104<=w2n a) ->~YIJ rec a).
{ intros a Ra(off&Off& ->);rewrite Yq in Ra by lia;lia. }
apply(YfHS s entry bs tx msg fence first hp(rec+n2w 104)%w frames C Map Me Hp Lim).
- intros p r I;destruct(Frames p r I)as(Fr&B);rewrite Yq by lia;auto.
- rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Path);reflexivity.
- intros k _;rewrite G;reflexivity.
- intros a A;apply Keep,Out;left;exact A.
- intros a A;apply Keep,Out;right;rewrite Yq in A by lia;exact A.
Qed.
Theorem YfHV {F}(s t:state 64 F)ev rec ret bs tx msg fence first frames:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall en z rr,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(rr,z) ->Yah rr ->YFL en bs tx msg fence first frames ->YFL z bs tx msg fence first frames) ->YFL s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YH p/\w2n ev+280<=w2n r+104) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YFL t bs tx msg fence first frames.
Proof.
intros M Empty Ev Cur Fr Gap Rlow Pro Cs Frames Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Cen:YFL en bs tx msg fence first frames).
{ destruct Cs as(Cc&Pk);split.
- apply(YfHL s en bs tx msg fence first frames Cc Pk); [exact(f_equal memaddrs Entry)|exact(f_equal be Entry)|intros k _;rewrite Glo;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(YfHG s en p r ltac:(unfold Yx;rewrite Mem,Glo;reflexivity)M Men(Pk p r I))). }
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Ev].
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Cur]. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ (forall k,List.In k Yzh ->FLOOKUP(globals before)k=FLOOKUP(globals z)k) /\ memaddrs before=memaddrs z/\be before=be z/\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|split;[exact(f_equal memaddrs S)|split;[exact(f_equal be S)|intros a _;reflexivity]]]]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv Yzh handler_registered_keys Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u), (f_equal memaddrs Res:memaddrs before=memaddrs u),(f_equal be Res:be before=be u).
split;[exact B|split;[reflexivity|split;[exact Cu|split;[|split;[|split]]]]].
+intros k H;rewrite(Keys k H);exact(f_equal(fun g=>FLOOKUP g k)Gs).
+rewrite Du;exact(f_equal memaddrs Hst).
+rewrite Bu;exact(f_equal be Hst).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Kb&Db&Bb&Mb).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
destruct(evaluate_invariants _ _ _ _ Tail)as(Dt&_&Bt&_).
pose proof(Pro en z rr Site Entry B Flow Cen)as(Cz&Pz).
pose proof Cz as(owns&Rt&_).
pose proof Rt as(hz&_&_&_&Hz&_&HzLim&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->Yfq ev rec a).
{ intros a A;split;[intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in A by lia;lia|intro E;subst a;rewrite R32 in A;lia]. }
assert(Kt:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->memory t a=memory z a).
{ intros a A;rewrite(f_equal memory End:memory t=memory last),<-(Mb a(Away a A)).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2(Away a A)))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
apply(YfHS z t bs tx msg fence first hz(ev+n2w 280)%w frames(conj Cz Pz)Mz(YI _ _ _ _ Run M)Hz HzLim).
- intros p r I;destruct(Frames p r I)as(Fp&Lp);rewrite Off by lia;exact(conj Fp Lp).
- rewrite(f_equal be End:be t=be last),Bt;exact Bb.
- intros k H;rewrite(f_equal globals End:globals t=globals last),G;exact(Kb k H).
- intros a A;apply Kt;left;exact A.
- intros a A;apply Kt;right;rewrite Off in A by lia;exact A.
Qed.
    Lemma YfHW {F}(s:state 64 F)bs tx msg fence first frames frames':Ycx s bs tx msg fence first frames ->(forall x,List.In x frames' ->List.In x frames) ->Ycx s bs tx msg fence first frames'.
Proof. intros(owns&Rt&Res)Sub;exists owns;split;[exact Rt|intros p r I;exact(Res p r(Sub _ I))]. Qed.
  Lemma YDb {F}(s t:state 64 F)p tab b len:Yl s p 136=panSem.Word tab ->memory t(p+n2w 136)%w=memory s(p+n2w 136)%w -> (forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->YeY t p b len ->YeY s p b len.
Proof.
intros P136 K136 Kh(tab' &keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
unfold Yl in*;rewrite K136,P136 in T136;injection T136 as<-.
rewrite(Kh 32 ltac:(cbn;auto))in K;rewrite(Kh 40 ltac:(cbn;auto))in N;rewrite(Kh 48 ltac:(cbn;auto))in O;rewrite(Kh 80 ltac:(cbn;auto))in C.
exists tab,keys,nodes,ord,cap;unfold Yl;auto 10.
Qed.
  End Qey.
Module QV0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qap Qab QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QU Qap Qau QZ Qa7 Qaa QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b QaS QP5.
Import SourceAllocation.
Import QE1 Qmi QfB Qbu Qau QV8 Qa2 QwM QMT QdT Qb1.
Import QT QU QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qh6 QZ Qfx Qgu QbQ Qbo QEx Qa2 Qvj QwK QMy QtD Qdu Qnh Qfa Qaa QZV QV8 QfB Qbu QwM Qau QaS Qae Qad QdT Qb1 QfP QdX Qgp QBh Qkh QbB0 Qey Qmi.
Open Scope N_scope.
Definition segQ {F}(Q:word 64->N->Prop)(x:state 64 F)(ev:word 64):=forall b len,YeY x ev b len ->Q b len.
  Theorem packet_state_preciseQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YeP s ev a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeY s p b len ->forall a,YD b len a ->memory t a=memory s a) ->segQ Q s ev ->YvQ t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Sq;split;[exact(YV8 s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
intros b len R;apply Sq;exact(YfHP s t ev rec b len(proj1 Ps)Own R).
Qed.
Theorem swap_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaE s ev rec -> (forall base cap,Yl s ev 8=panSem.Word base ->Yl s ev 232=panSem.Word cap -> (forall l,Yl s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->YvQ t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye0s s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaJ in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ymy.
destruct(YVg s ev rec b(w2n c)hp(YfC s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ymy;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ymy.
destruct(YJt s p r b0 len a(YfC s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
Qed.
Theorem stack_phrase_packetQ {F}(Q:word 64->N->Prop)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->Y3b s ev rec ->Yl s ev 88=panSem.Word l ->YEY s ev rec l ->evaluate(stmt,s)=(r,t) ->YaX r ->segQ Q s ev ->YvQ t ev rec tail/\segQ Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Yt0 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YvG s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,Yna ev rec a ->YvG s ev a ->memory t a=memory s a)by(intros a K A;exact(Yf9U stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yna ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YTQ Yd96 Yjt Ynv];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YVg s ev rec base(w2n cap)hp(YfC s ev rec Act)Fe Hp Low Fit ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf9V s ev rec hp a(YfC s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YJt s p q b len a(YfC s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
Theorem exception_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yn s hp ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->YvQ t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(Ypr s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Yfq ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(Yf9S s ev rec hp a(YfC s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YJt s p q b len a(YfC s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb;lia.
Qed.
End QV0.
Module Q4p.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe Qap Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 QfB Qs7 Qbu QV8 Qa2 QwM.
Import QT QN QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QbK Qaq QEx Qa2 Qvj QwK QMy QtD Qdu Qnh Qfa Qaa QV8 QfB Qs7 Qbu QwM Qae Qad Qgp QBh Qkh Qey.
Open Scope N_scope.
Import QV0 QMy Qkh QBh QX4 QdM QbK.
Local Opaque Yi guestAst evaluate.
  Lemma YfHX {F} root(start:state 64 F)rootf stack ev rec tail l:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->forall site f args,YcN f=true ->YJ site f args ->YcR root start(fun x=>xinv ev rec tail l x)site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At Lx Enter Body Fl.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(Y8o root start ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Plx L88))Enter Body Fl)as(St&Plt&L88t).
split;[exact St|split;[|exact(conj Plt L88t)]].
destruct(YUC x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YDF root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YvG x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,Yna ev rec a ->YvG x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YD9 root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yna ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(YV8 x t rootf stack ev rec tail hp N Px Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Body)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YTQ Yd96 Yjt Ynv];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YVg x ev rec base(w2n cap)hp(YfC x ev rec Act)Fe Hp Low Fit ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf9V x ev rec hp a(YfC x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros pp q b len In Rs a Cw.
destruct(YJt x pp q b len a(YfC x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.
Import Qzh Qey Qs7.
  Lemma YfHY {F} root(start:state 64 F)rootf stack ev rec tail l bs tx msg fence first:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->forall site f args,YcN f=true ->YJ site f args ->YcR root start(fun x=>xinv ev rec tail l x/\Ycx x bs tx msg fence first((ev,rec)::tail))site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At(Lx& (owns&Rt&Res))Enter Body Fl.
split;[exact(YfHX root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl)|].
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YUC x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YDF root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YvG x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,Yna ev rec a ->YvG x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YD9 root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->Yna ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
assert(Owned:forall a,YeP x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YVg x ev rec base(w2n cap)hp(YfC x ev rec Act)Fe Hp Low Fit ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf9V x ev rec hp a(YfC x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YTQ)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YTQ Yd96 Yjt Ynv];cbn;auto 12).
exists owns;split.
- apply(YHm x t bs tx msg fence first h h owns Rt H); [unfold Yn in*;rewrite(Keys _(Kin _(or_introl eq_refl)));exact H|exact Ah|lia|exact(Keys _(Kin _(or_intror(or_introl eq_refl))))|exact(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl)))))|exact Dom|exact Be|].
intros a A;apply Words;change(w2n Yy)with scratchStart in Hi;lia.
- intros pp q[E|I]b len Seg.
+injection E as E1 E2;subst pp q.
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YDb x t ev tab b len P136);[|intros i Ii|exact Seg].
*apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
*apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ymh _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YfC x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YDb x t pp tab' b len Q136);[|intros i Ii|exact Seg].
*apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Q4p.
Module QbCK.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF Qbx QVD Qm3.
Import alignment.
Import Qmd QnT QaE Q70.
Definition YfHZ driver:=fold_left YQm YbrV(YbrU driver|+(strlit "state_restore",Yapp YbQ)).
Local Opaque YavR YbrS YbrT Yi Yh guestAst YaI.
Definition YfHa:=YaI(YfHZ YcM8)(strlit "process_message_call").
End QbCK.
Module QbCL.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qq4 Qhj QbY Qem Qxv Qmd Qbx.
Import HostMemory.
Import FrameIterationWork.
Import Qj0 Qxg Qsy Qxw QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import QDk Qie Qmd QbCK.
Definition YfHb:=Eval vm_compute in match YfHa with Some n=>n|None=>0 end.
Definition YfHc:=Ybsn YfHb YbrO.
Definition YfHd:=Eval vm_compute in match YfHc with Some n=>n|None=>0 end.
Local Opaque YaI YbrW YbZ Ybsn Yant YfHb YfHd YbrL YbrO YcDY YbtZ.
End QbCL.
Module QbCM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ QaV Qbo Qaj QNU Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx QL0 Qc9 Qbr QarP Qbf QbX Qa3C.
Import QarU.
Import QarS QarO QarQ QarR QarT QarV QarW QarX QdE QadW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfHe {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaX r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YgQ u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(YdC8 en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height FitsI FitsJ(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YfHf {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first account storage:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye14 key a b,x)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye10 key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye10 eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye11 key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye11;change(match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye10 key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye14 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YgQ x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye12 a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YfHe x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(YfHe x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(YtG Ye13 u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YfHg {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "imm")imm ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1A,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye1A in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdC3 s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye18 en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye19,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye19,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YgQ last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHf x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(YgQ u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YgQ u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHh {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1C,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1C in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdC3 s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfI v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye1A,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1A,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YgQ last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHg x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval(YgQ u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YgQ u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHi {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1C,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YtG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfHh x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ Charge M)Fr(YtG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YfHj {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1L,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye1L in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdC3 s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadY false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye1K,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1K,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YSh false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(Yadc false i j)as Bound;cbn iota in Bound.
match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YgQ last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHf x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YSh false i j)res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(YgQ u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YgQ u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHk {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1S,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye1S in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye1O,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(YtG Ye1O s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live Branch Flow).
- pose proof(Ye1R s x _ _ Q R Branch)as Facts.
pose proof(Ye1J imm Small)as Fit;unfold Ye1H in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(YfHj x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ Branch M)Fr I J Bi Bj(YgQ s x ev rec bs pl rows n bo arr tx log builder msg fence first account storage E Live)Run Flow).
Qed.
Theorem YfHl {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1U,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye1U in Run;destruct(Ye1V _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye1V _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye1V _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(YgQ t5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage ltac:(congruence)).
exact(YfHk s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Small eq_refl eq_refl(YgQ s s5 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)E5 Flow).
Qed.
Lemma YfHm {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1Y,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye1Y in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye1X,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(YtG Ye1X s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye1X Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(YfHl s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Imm Small Live E Good).
Qed.
Theorem YfHn {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye1a,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye1a in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdJ(arithmetic_reader 1)(Yb3 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Ygl u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdC3 s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye1G en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye1Y,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye1Y,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YgQ last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfHm x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval Small(YgQ u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Ygl ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YgQ u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfHo {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye1a,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YtG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfHn x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YI _ _ _ _ Charge M)Fr(YtG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QbCM.
Module QbCN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdE QadU Qadh QbCM QgA.
Theorem YfHp {F}(s t:state 64 F)b bs pl rows n bo arr tx log builder msg fence first: (b=231 \/b=232) ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Choices Fetch M(ev&rec&a&st&Fr&Low&Gap&Live)Call.
exists ev,rec,a,st;refine(conj Fr(conj Low(conj Gap _))).
apply(YdC5 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya2 s(n2w b))in*.
pose proof(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
destruct Choices as[E|E];subst b.
- apply(YdCa en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_swapn")=Some([],(Yh guestFn_op_swapn,One)))by(vm_compute;reflexivity);rewrite H;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;exact(YfHi entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(YgQ en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
- apply(YdCa en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_exchange")=Some([],(Yh guestFn_op_exchange,One)))by(vm_compute;reflexivity);rewrite H;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;exact(YfHo entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(YgQ en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
Qed.
End QbCN.
Module QbCO.
Import Base Classical.
Import words.
Import QgA Qadi.
Import panSem.
Open Scope N_scope.
Definition YfHq:list nat:= [4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
  Definition YfHr(i:nat):=if List.existsb(Nat.eqb i)YfHq then true else YdCe(N.of_nat i).
Lemma YfHs:List.forallb YfHr(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfHt {F}(s:state 64 F)(op:word 8):~Yf6n s op ->List.In(N.to_nat(w2n op))YfHq.
Proof.
intros Other.
pose proof YfHs as Check.
apply List.forallb_forall with(x:=N.to_nat(w2n op))in Check.
2:{ apply List.in_seq;pose proof(w2n_lt op)as Bound;change(w2n op<256)in Bound;lia. }
unfold YfHr in Check;rewrite N2Nat.id in Check.
destruct(List.existsb _ _)eqn:E.
- apply List.existsb_exists in E as(i&Inside&Equal).
apply Nat.eqb_eq in Equal;now rewrite Equal.
- exfalso;apply Other;left;now left.
Qed.
End QbCO.
Module QbCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp Qa3 QaP QgA Qcs QF7.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@Ym3 F bs pl rows n bo arr tx log builder msg fence first.
End Finish.
End QbCP.
Module QbCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp Qa3 QaP QgA Qcs QF7.
Import extra.
Import QbCP.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@Ym3 F bs pl rows n bo arr tx log builder msg fence first.
End Finish.
End QbCQ.
Module QbCR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp Qa3 QaP.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.
End Initialized.
End QbCR.
Module QbCS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp Qa3 QaP QgA QbCO QbCQ QbCP Qcs.
Definition YfHu:=List.filter(fun i=>negb(Nat.eqb i 231||Nat.eqb i 232))YfHq.
Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let live:=@Ym3 F bs pl rows n bo arr tx log builder msg fence first.
End DriverRows.
End QbCS.
Module QbCT.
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
Import QN QT QJ Qaf Qgj QvQ Qwl Qef.
Import alignment.
Import QaQ QOy Qs5 Qwl Qgj QvQ QG QJ Qav QQ QaX QU QN QT Qac Qag Qaf QY.
Import ProtectedGlobal.
Import QNC QcT QGy QbX.
Import QN5 QMh QK9 Qaq QaW QJ7 QeI Qaa QKl QOA QOz QKH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Division.
Variable wide:bool.
Let arith_body:=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Example arith_writers_checked:effect_body YcTj(fun _ _=>false)(returning_tree YeSo 12)arith_body=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Definition YfHv {F}(en:state 64 F) (ws:word64):= (forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) /\ (forall u,reached arith_body en QGy.scan_body u ->exists buf m,FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\Ya u(strlit "u")buf/\Ya u(strlit "m")m/\ YSL u(strlit "d") /\w2n m<=16).
Theorem YfHw {F}(en z:state 64 F)ws a rv:mapped en ->w2n ws+640<=w2n a ->YfHv en ws ->evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound(Pack&Dig)Run.
assert(Front:Ybl5 arith_body en a YeSo).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Pack _ At)as(p&Ptr&Fit).
apply(Yaeb _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(YaeX u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(Dig _ At)as(buf&m&W&U&L&N&Cap).
exact(YeSe u t ws buf m a v(path_mapped _ _ _ _ M At)W U L N Cap Bound Body). }
exact(Ybl7 _ en a(proj1 M)YcTj(fun _ _=>false) (returning_tree YeSo 12)(YcTl _ _ en a(proj1 M)Front 12)(YcTk _ en a)ltac:(intros;discriminate)_ arith_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
Theorem YfHx {F}(en u:state 64 F):code en=Yi ->reached arith_body en QGy.scan_body u ->exists buf m,Ya u(strlit "u")buf/\Ya u(strlit "m")m/\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygm(YctP false)(fun _=>false)(fun f=>bool_decide(f=Y9U false))Decls Parents _ en u _ C(ltac:(destruct wide;reflexivity):excludes_site(Yiw(YctP false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call& (vs&Args&Lookup&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All&Root);pose proof(YaR _ _ All arith_body _ _ _ C ltac:(destruct wide;reflexivity)At)as Good.
assert(Count:YeTD args=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];change(negb(YeTD args)=false)in Good;now apply negb_false_iff in Good. }
destruct(YeTF st args vs Count Args)as(inp&m&d& -> &Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yb0D,(QGy.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YN _ _ C _ _ At)in Lookup.
destruct(YeTG _ _ _ _ _ _ _ _ Fn Lookup)as(buf&U&L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import QeI QK9.
Theorem YfHy {F}(en z:state 64 F)ws a rv:mapped en ->FLOOKUP(globals en)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a -> (forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) -> (forall u,reached arith_body en QGy.scan_body u ->YSL u(strlit "d")) ->evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(YfHw en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(YfHx en u(proj1 M)R)as(buf&m&U&L&Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)Yiu=Some(ValWord ws)).
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(proj1 M) (ltac:(destruct wide;reflexivity):keeps_key Yiu YNl arith_body=true)R));exact W.
Qed.
Theorem YfHz {F}(start en u:state 64 F):code start=Yi ->reached QG.entry_call start arith_body en ->reached arith_body en QGy.scan_body u ->YSL u(strlit "d").
Proof.
intros C Root R;pose proof(YN _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygm(YctP false)(fun _=>false)(fun f=>bool_decide(f=Y9U false))Decls Parents _ en u _ Ce(ltac:(destruct wide;reflexivity):excludes_site(Yiw(YctP false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All&Safe&Four&Wide);pose proof(YaR _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YeT8 p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YeT9 ?q=false=>change(negb(YeT8 q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc7 _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=Y9U false/\ Yb0F=args)in Call;destruct Call as[_<-].
exact(YeTB st(strlit "b")8 _ _ _(YN _ _ C _ _ Full)Entry(YcsG _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(Yc7 _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];destruct Call as[_<-];[exact(YeTB st(strlit "m")4 _ _ _(YN _ _ C _ _ Full)Entry(YeT0 true _ _ C Full))|exact(YeTB st(strlit "m")16 _ _ _(YN _ _ C _ _ Full)Entry(YeT0 false _ _ C Full))].
Qed.
Theorem YfI0 {F}(start en z:state 64 F)ws a rv:mapped start ->reached QG.entry_call start arith_body en ->FLOOKUP(globals en)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n a ->evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(YfHy en z ws a rv Me W Room);[|intros u R;exact(YfHz start en u(proj1 M)Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark&_&Decls&Parents&_).
destruct(Ygm(YctP true)(fun _=>false)(fun f=>bool_decide(f=Y9U true))Decls Parents _ en u _ Ce(ltac:(destruct wide;reflexivity):excludes_site(Yiw(YctP true)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All&Safe&Pack);pose proof(YaR _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YeTJ p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YeTK ?q=false=>change(negb(YeTJ q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)Yiu=Some(ValWord ws))by(rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _ Ce(ltac:(destruct wide;reflexivity):keeps_key Yiu YNl arith_body=true)At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc7 _ _ _ _ _(proj1 M)Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]]; [exact(YeTM false start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)|exact(YeTM true start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k&_&P);pose proof(Yc7 _ _ _ _ _(proj1 M)Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(YeTN k start st args ls rt ws(proj1 M)Full Wst Call Entry Fit).
Qed.
End Division.
End QbCT.
Module QbCU.
Import QaD Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap Qbv Qbe QaJ QadQ QjU QcU Qfu Qb2 Qw2.
Lemma YfI1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s hp child a b ->Ybi s child msg ->YH child ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->YfF t hp child a b/\Ybi t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdBo s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Ylb bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaT s hp r ->Yau owns r ->YaT t hp r).
{ intros r Row Sep;apply(Yfc s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(Yerk s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).
assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YfF;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybi in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdE Qes Qct QaG QbQ.
Theorem YfI2 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte W((Ev&Cur&Empty&St) &G& (hp&Rows) &Links).
pose proof(YfI1 s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt&Lt).
pose proof(Yerl s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Small;unfold Yl;apply W.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya9,YF,empty_word,Yhs in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbCU.
Module QbCV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaf.
Import Qa4 RunInvCont.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 QaV Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 SiteTracker.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QQ.
Import extra.
Import QaM QG.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbCT QbCU QdE Qa4 QrV QeI QaV.
Definition arithmetic_kernel(wide:bool):=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Theorem YfI3 {F} wide(start s t:state 64 F)ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:mapped start ->reached QG.entry_call start(arithmetic_kernel wide)s ->YH ev ->FLOOKUP(globals s)Yiu=Some(ValWord ws) ->w2n ws+640<=w2n bs ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yah r ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M At Fr Ws Fit L Run Flow;pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro key.
exact(YbU key _(YbM key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfI2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Gl Dom Byte);[|exact L].
intros addr Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfI0 wide start s t ws addr rv M At Ws ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Ylq _(YkU 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End QbCV.
Module QbCW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ Qag ProtectedGlobal QY.
Import Qfx Qgu Qak QbK Qaq Qac Qaf Qfa QaF Qaj Qm7 Qob QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdJ QUN QWn QdE QbCV QeI QDZ Qgz QadU.
Definition division_boundary(f:mlstring):=YcN f||bool_decide(f=strlit "u256_divmod") ||bool_decide(f=strlit "u256_mulmod").
Definition YfI4 op:=Yyl division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qat.table_instance.
Let P:=fun x:state 64 F=>Ygl x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yiu=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma YfI5 site f args:YcN f=true ->YJ site f args ->YcR Yz s P site f args.
Proof.
intros Check Here;pose proof(path_mapped _ _ _ _ M Root)as Ms.
intros x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbM k 7 f((proj1(forallb_forall _ _))Ks f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd9Q x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdBu x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdBv(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Ynt x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdC2(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Ynt x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YfI6 site f args:division_boundary f=true ->YJ site f args ->YcR Yz s P site f args.
Proof.
intros B Here;unfold division_boundary in B;repeat rewrite orb_true_iff in B.
destruct B as[[Stack|Div]|Mul];[exact(YfI5 _ _ _ Stack Here)|apply bool_decide_spec in Div;subst f|apply bool_decide_spec in Mul;subst f];intros x p ls rt o z Visit L Enter Run Good;pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C;pose proof Enter as(vs&_&Look&_).
- assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(arithmetic_kernel false,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(arithmetic_kernel false)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
apply(YfI3 false start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(reached_trans _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(YgQ x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yiu YNl Yz=true)Entry));exact Ws.
- assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(arithmetic_kernel true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached Yz s(arithmetic_kernel true)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
apply(YfI3 true start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(reached_trans _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(YgQ x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yaf _ _ workspace_table_checked _ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yiu YNl Yz=true)Entry));exact Ws.
Qed.
Theorem YfI7(t:state 64 F)op:YfI4 op=true ->eval s Yar=Some(ValWord op) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdC5 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfI4,Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=Ya2 s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(Yjn Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YH3 _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yl2 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdC3 x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YvW Yz s P Transport _(Yqm _ _ P Transport division_boundary YfI6 Ms 5)Ms leaf Check en r z At _ Body _).
- exact(YgQ s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End ArithmeticDispatch.
Example arithmetic_dispatch_bytes:List.forallb(fun i=>YfI4(n2w i))[4;5;6;7;9]=true.
Proof. vm_compute;reflexivity. Qed.
End QbCW.
Module QbCX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaF Qap FrameIterationWork.
Import Parameters.
Import Qbp Qa3 QaP QgA QbCQ QbCP Qcs QbCS.
Import SourceSemantics.
Import QbCW Qlh Qah.
Definition YfI8:list N:=[4;5;6;7;9].
Definition YfI9:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))YfI8))YfHu.
Theorem YfIA input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->List.In(w2n op)YfI8 ->eval s Yar=Some(ValWord(w2w(op:word 8))) ->Ym3 bs pl rows n bo arr tx log builder msg fence first s ->evaluate(Yz,s)=(None,t) ->Ym3 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(Y99 input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfI7 start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End QbCX.
Module QbCY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaj Qdx Qbo Qbk Qaq Qac.
Import Qfz SiteTracker.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->Yhc root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem YfIB:Yfm Yqe allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaX r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YJ site f args ->Yhc root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Y8 _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.Qfz.Ydgm root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End QbCY.
Module QbCZ.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap Qbe QdE Qes Qct QaG QbQ QJy Qeu Qaj5 Qba Qaz.
Theorem YfIC {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b ret:YH ev ->code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr C Key Ord((Ev&Cur&Empty&St) &G& (hp&Rows) &Links)Run.
destruct Ord as(Lo&Hi).
destruct(YjU s t(YE bs)ret C Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YdBt s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr(conj Lo Hi)Dom Byte W)as(Rt&Lt).
pose proof(YdaF s t _ _ _ _ _ _ _ _ _ _ _ _ G Lo Hi Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Small;unfold Yl;apply W;right.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya9,YF,empty_word,Yhs in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbCZ.
