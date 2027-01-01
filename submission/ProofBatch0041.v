From Candidate Require Import ProofBatch0021 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0024 ProofBatch0034 ProofBatch0040 ProofBatch0036 ProofBatch0023 ProofBatch0028 ProofBatch0025 ProofBatch0003 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0001 ProofBatch0008 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0022 ProofBatch0010 ProofBatch0035 ProofBatch0039 ProofBatch0037 ProofBatch0019 ProofBatch0020 ProofBatch0017 ProofBatch0011 ProofBatch0027 ProofBatch0015 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require List FunctionalExtensionality.
Module QYX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbA QN QJ Qaf QaJ Qvw Ql7 QYC QcQ Qv2 Qdg Qav QkC QiP.
Open Scope N_scope.
Definition Ybqf(p:prog 64):=match p with|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"]) |_=>false end.
Example depth_observer_excluded:forallb(YaF Ybqf YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:Yq8 Ya1.
Proof. intros k[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=Yi.
Hypothesis Prior:Ybqd en cap lower.
Lemma Ybqg x:reached Ya1 en(fst x)(snd x) ->Yq8(fst x) ->YZP(Yeq cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLg YJJ(Yeq cap)_ lower p s(YJ _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Ybqc;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YbLt p s q u Edge(YJ _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YOh _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Ybqe en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma Ybqh p s q u:reached Ya1 en p s ->Yq8 p ->child_run p s q u ->YZP(Yeq cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YbLt p s q u Edge(YJ _ _ Code _ _ Site)Safe)as[Child|W].
- exact(Ybqg(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(Ybqe en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma Ybqi p s q u:reached Ya1 en p s ->Yq8 p ->Yeq cap(globals s) ->child_run p s q u ->lower<=clock u ->Yeq cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(Ybqh _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Ybqh _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Ybqh _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Ybqh _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem Ybqj:Yeq cap(globals en) ->forall p s,reached Ya1 en p s ->Ybqf p=true ->lower<=clock s ->Yeq cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(Yq8 p/\(lower<=clock s ->Yeq cap(globals s))) \/excludes_site Ybqf YmW p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLt _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|intro L;apply(Ybqi _ _ _ _ Path Safe(Range ltac:(pose proof(YBD _ _ _ _ H);lia))H L)].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeP Ybqf YmW depth_observer_excluded _ _ _ _ _ _ C Enter(YbLv f In)).
+right;exact(YAN Ybqf YmW depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_&V)|X];[exact(V Low)|].
pose proof(YaU _ _ depth_observer_excluded p s p s(YJ _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Within.
Theorem Ybqk {F}(en s:state 64 F)cap p:code en=Yi ->Yeq cap(globals en) ->reached Ya1 en p s ->Ybqf p=true ->Yeq cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(Ybqj en cap(clock s)C _ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(Yay _ _ _ _ Visit);lia.
Qed.
End QYX.
Module QaEx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QkC Qaq Qvw Ql7 QiP QBW Qtb Qv2 QzD QaJ.
Import Qaf FrameIterationWork Qa4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QbA ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QaJ Qvw Qaq Qq4 Qa97 Qar Qv2 Ql7 QkC QiP Qav.
Local Opaque Yi guestAst evaluate.
Import QzD Qoz.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbLx root start lower.
Lemma Ybql p s q u:reached root start p s ->YbLq p s q u ->YZP YbLo(lower-1)q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t E Ok Low Arena.
pose proof(YJ _ _ Code _ _ Site)as C;destruct Enter as(vs&A&L&Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold YbLr in X;rewrite D in X.
pose proof(Yb2q _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YbLi f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YQX _ _ _ _ Site)Base)Arena(Release p s f args body ls sh Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem Ybqm x:reached root start(fst x)(snd x) ->Yq8(fst x) ->YZP YbLo(lower-1)(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YJ _ _ Code _ _ Site)as C.
apply(YbLg YJJ YbLo YbLp(lower-1)p s C Normal).
intros q u Edge;destruct(YbLt p s q u Edge C Normal)as[Safe|W].
- exact(IH(q,u)(YOh _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Ybql _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLx root start lower.
Let Valid p(s:state 64 F):=Yq8 p/\(lower-1<=clock s ->YZ s).
Let Closed p:=excludes_site heap_observer YmW p=true.
Lemma Ybqn p s q u:reached root start p s ->Yq8 p ->child_run p s q u ->YZP YbLo(lower-1)q u.
Proof.
intros Site Pure Edge;destruct(YbLt p s q u Edge(YJ _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(Ybqm root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Ybql root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma Ybqo p s q u:reached root start p s ->Valid p s ->child_run p s q u -> (lower-1<=clock u ->YZ u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YBD _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(Ybqn _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Ybqn _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Ybqn _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Ybqn _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaF observer YmW)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLx root start lower.
Let Valid p(s:state 64 F):=Yq8 p/\(lower-1<=clock s ->YZ s).
Let Closed p:=excludes_site observer YmW p=true.
Theorem Ybqp:YZ start ->Yq8 root ->forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->YZ s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(YbLt _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(Ybqo root start lower Code Base Releases _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(YeP observer YmW Excluded _ _ _ _ _ _ C Enter(YbLv f W)).
+right;exact(YAN observer YmW Excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaU observer YmW Excluded p s p s(YJ _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Observed.
Local Opaque guestAst Yi evaluate.
End QaEx.
Module QaEy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QN QYX QYC QaEw QaEx QzD Qg0 QJ Qaq Qaf QaJ QG QQ Qar Qdg QA2 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ybqq {F}(start en s:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ya1 en ->YZ en ->reached Ya1 en p s ->Ybqf p=true ->YZ s.
Proof.
intros M B Root Init At Seen;pose proof(YJ _ _(proj1 M)_ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(Ybqp Ybqf depth_observer_excluded Ya1 en(clock s+1)C(eq_trans(YQX _ _ _ _ Root)B)_ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(Ywo start M B q u args b ls sh w(reached_trans _ _ _ _ _ _ Root Visit)_(N.le_0_l _)Enter Word);destruct q;exact Here.
- split;intros ->.
+destruct no_frame_reset as(Table&H);pose proof(YaU _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+pose proof(Ybqa en u q args C Visit Here)as ->.
refine(YbMI Ya1 en u q b ls sh w hp fp sp C(proj2(proj2 depth_release_check))Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st)_ st _ Mark eq_refl eq_refl).
pose proof(Yay _ _ _ _ Mark);lia.
Qed.
End QaEy.
Module QkG.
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
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QbD Qaq QhS Qac Qdu Qao.
Import asm.
Import panLang.
Import QhA.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QZT QaEp QWM QYX QcQ Qar QaAL Qa5s QlW.
Definition YgG {F}(en:state 64 F)(addr:word 64):=forall p s,reached YaM en p s ->Ybqf p=true ->Yeq(w2n addr)(globals s) /\ YZ s.
Lemma Ybqr p f args:YN p f args ->(f=strlit "compute_jumpdests" \/f=strlit "decode_account_from_leaf") ->Ybqf p=true.
Proof. intros Here N;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];destruct N as[->| ->];reflexivity. Qed.
Lemma Ybqs {F}(en:state 64 F)addr initial:mapped en ->YgG en addr ->forall site args,YN site(strlit "compute_jumpdests")args ->YcR YaM en(Ynp addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
exfalso;exact(Yn2 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t x(proj1 M)Run). }
destruct(YbVR s t args b ls rt v M Enter Run)as(len& -> &Len&Fit).
destruct(Ord _ _ At(Ybqr _ _ _ Here(or_introl eq_refl)))as[(fp&sp&Fp&Sp&Range)_].
destruct(Y3l(set_locals ls(dec_clock s))t len fp sp v(proj1 M)Len Fit Fp Sp(proj1 Range)Run)as(bm&_&_&Ext&_&Keep).
unfold Ynp in*;rewrite Keep;[exact Prior|right;lia].
Qed.
End QkG.
Module QaEz.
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
Import QdL QT.
Open Scope N_scope.
Import Qa6D QJ Qap Qkk Qbf.
Definition row_cost parts price cap:=YE(YAu parts)+(YE(YAu parts)+price)*cap.
Definition Ybqt:=Ydp YtL.
Lemma Ybqu {F} root(start:state 64 F):YhX root start YtL.
Proof. intros f ps p sh n D P;apply Ydy;exact(Yaud _ _ _ _ _ D P). Qed.
End QaEz.
Module QyM.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Definition Ybqv:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End QyM.
Module Qyw.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qbf QT QN.
Open Scope N_scope.
Import panSem.
Import QTu Q50 QJ.
Definition Ybqw(builder merge:N)f:=if decide(f=strlit "update_builder_from_tx")then Some builder else if decide(f=strlit "merge_tx_into_block")then Some merge else None.
Definition Ybqx a b:=Ydp(Ybqw a b) (Yh guestFn_incorporate_tx_into_block).
Definition Ybqy:=6+builder_work+YauQ.
Example checked_incorporation_quote:Ybqx builder_work YauQ=Some Ybqy.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi builder_work YauQ.
End Qyw.
Module QTF.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbZ QT QN.
Open Scope N_scope.
Import Ast.
Import Qva.
Local Opaque Yi.
Import QbY QJ QaR.
Lemma Ybqz {F} root(start s u:state 64 F):reached root start Yet s ->Yan tx_guard s=true ->evaluate(YdI,dec_clock s)=(None,u) ->reached root start YdI(dec_clock s) /\ reached root start Yet u.
Proof.
intros R G B;unfold Yan in G;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in G as[W C];apply Bool.negb_true_iff in W,C.
assert(NZ:w<>n2w 0)by(intro Z;assert(K:bool_decide(w=n2w 0)=true)by(apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End QTF.
Module QaF0.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 Q6a Q5I Q6m QSV.
Definition Ybr0:N:=10^84.
Import QaR.
Definition Ybr1:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.
Local Opaque Ybr1 YauT Ybr0 Yau4 Yau0 Y1I.
End QaF0.
Module Qm7.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QSV QYI QXa QoB.
Definition Ybr2:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition Ybr3:N:=10^83.
Definition Ybr4(driver:N):=YavT|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",Ybr2) |+ (strlit "run_frames",driver).
Definition Ybr5:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition Ybr6 driver:=fold_left YRm Ybr5(Ybr4 driver).
Import alignment.
Example startup_budget_checked:entry_quote YasC=Some Ybr2.
Proof. vm_compute;reflexivity. Qed.
Definition Ybr7:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.
Local Opaque YavT Ybr2 Ybr3 Yi Yh.
End Qm7.
Module QyF.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QjK QSV QYI.
Import Qm7 FrameIterationWork Qa4 Qqm Qa50.
Definition Ybr8:=List.map strlit[
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].
Definition Ybr9:=89571714699644032633136825656356630775826095516828596769357053642407980.
Local Opaque YavT Ybr2 Yi Yh Yasn Yaa9.
End QyF.
Module QaF1.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qgb Qdd QmT.
Definition YbrA p ticks cap:=(4+Yne p ticks)*cap.
Definition YbrB:=635392250123051364570218746521627260942264.
Definition YbrC:=1759453929110314608297175695559076690031691968793.
Local Opaque Yb0v Yne Yi evaluate.
Definition YbrD:=4621034552770935630870110555890394588754577.
Definition YbrE:=1759453929110314609384625226431293441707975661135.
End QaF1.
Module QaF2.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 Qi6 QjK Q6a QyM Qm7.
Import HostMemory.
Import FrameIterationWork.
Section Prices.
Variables Ybr7 YbrF:N.
Definition YbrG:=YasV Ybr7 YauT Ybqv Yass.
Local Opaque Ybqv Yi.
End Prices.
End QaF2.
Module QnV.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QjK QSV QbQ QYI QoB.
Import Qm7 FrameIterationWork Qa4 Qqm Qbf.
Import QyF Qva Qa50.
Definition YbrH decoder:=(YavT|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",Ybr2)) |+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+Yaa9(2^64)).
Definition YbrI decoder:=fold_left YRm Ybr8(YbrH decoder).
Definition YbrJ decoder:=Ydp(YaN(YbrI decoder))YR.
Definition YbrK:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:YbrJ Yafn=Some YbrK.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YavT Ybr2 Yi Yh Yasn Yaa9.
End QnV.
Module QaF3.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT Qb4 Qa39.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qke Qap Qls QAC QsI QrZ QpF.
Local Opaque Yi evaluate.
Lemma YbrL:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbrM input(s t:state 64 HostMemory):mapped s ->Yad8 input s ->evaluate(Yga,s)<>(None,t).
Proof.
intros M Big E;unfold Yga in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite YbrL in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
eapply(YadN input(set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_&&_)%bool;[|discriminate].
eapply(Y5A Ya1a);[reflexivity|exact E].
Qed.
Definition YbrN:=1+(YE Yga+(YadK+Yaih)+0).
Lemma YbrO input(s:state 64 HostMemory)tail:mapped s ->Yad8 input s ->Ybr s(Seq Yga tail)YbrN.
Proof.
intros M Big;apply Yr7.
- apply YaKi;[exact M| |exact Yaii].
intros ps p ret ls Fn;rewrite YbrL in Fn;injection Fn as _<- _.
exact(YadL input(set_locals ls(dec_clock s))M Big).
- intros mid E;exact(False_rect _(YbrM input s mid M Big E)).
Qed.
End QaF3.
Module QaF4.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qhz.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YbrP {F} (initial:ffi.ffi_state F)p:=forall(s t:state 64 F)r,mapped s ->panSem.ffi s=initial ->evaluate(p,s)=(r,t) ->successful r ->panSem.ffi t=initial.
Definition YbrQ {F} (initial:ffi.ffi_state F)f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 F)v,mapped s ->panSem.ffi s=initial ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->panSem.ffi t=initial.
Definition YbrR {F} initial allow:=forall f,allow f=true -> @YbrQ F initial f.
Import finite_map.
Import string.
Definition inert_primitive(p:prog 64) :=match p with|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>host_check allow a&&host_check allow b|Dec _ _ _ b|While _ b=>host_check allow b|DecCall _ _ f _ b=>allow f&&host_check allow b|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f|panLang.Call(Some(Some(k,key),None))f _=>allow f|_=>inert_primitive p end.
Lemma YbrS {F} initial p:inert_primitive p=true -> @YbrP F initial p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat first[solve[injection E as<- <-;exact A]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
all:injection E as<- <-;destruct v;exact A.
Qed.
Lemma YbrT {F} initial g b: @YbrP F initial b -> @YbrP F initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YI _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.
Lemma YbrU {F} initial allow: @YbrR F initial allow ->forall p,host_check allow p=true -> @YbrP F initial p.
Proof.
intros Env p;induction p;cbn[host_check];try apply YbrS;try apply IHp;try(intros Check;apply YbrT,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YI _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YI _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Import finite_map.
Import string.
Definition YbrV(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if host_check allow p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma YbrW {F} initial allow f: @YbrR F initial allow -> @YbrR F initial(YbrV allow f).
Proof.
intros Env;unfold YbrV;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(host_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(YbrU initial allow Env body Check st t _ M A Run I)end.
Qed.
End QaF4.
Module QaF5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaF4 Qbr Qo3 Qd9 Qke QT.
Open Scope N_scope.
Definition YbrX:=fold_left YbrV Yail(fun f=>bool_decide(f=strlit "trap_with")).
Lemma YbrY {F} initial:@YbrR F initial YbrX.
Proof.
apply(Ypn YbrV(@YbrR F initial) (YbrW initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite YO8 in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exfalso;exact(YRh _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel(p:prog 64):=match fuel,p with|S n,Seq a b=>host_check YbrX a&&prefix_host_check n b|_,_=>true end.
Example startup_host_checked:prefix_host_check 14(Yh guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check YbrX Ya1m=true.
Proof. vm_compute;reflexivity. Qed.
End QaF5.
Module QaF6.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT Qb4 QfS Qa39.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qd9 Qke Qap QpF.
Local Opaque Yi evaluate.
Import QaF3 QaF5 QaF4 Qd9 Qbf QbQ Qhz QQ QaY Qmv QqJ Qk3 QfS Qax Qek.
Lemma YbrZ input(s t:state 64 HostMemory):Yad8 input s ->panSem.ffi t=panSem.ffi s ->sh_memaddrs t=sh_memaddrs s ->Yad8 input t.
Proof. intros(O&H&D&B)E S;unfold Yad8;rewrite E,S;auto. Qed.
Definition Ybra input p n:=forall s,mapped s ->Yad8 input s ->Ybr s p n.
Lemma Ybrb input fuel p tail a b:prefix_host_check fuel p=true ->fine_prefix fuel(YaN Yaim)p=(Some a,tail) ->Ybra input tail b ->Ybra input p(a+b).
Proof.
revert p tail a b;induction fuel as[|n IH];intros p tail a b Safe Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[prefix_host_check]in Safe;apply Bool.andb_true_iff in Safe as[Left Rest].
cbn[fine_prefix]in Q;destruct(fine_prefix n(YaN Yaim)p2)as[[v|]q]eqn:T;destruct(Ydp(YaN Yaim)p1)as[w|]eqn:V;try discriminate Q;injection Q as<- <-.
change(Ybra input(Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b)with(1+(w+(v+b)))by lia.
intros s M Big;apply Yr7.
+intros r t k;exact(Yeg _ Yain _ _ V s r t k M).
+intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(IH _ _ _ _ Rest T Right u(YI _ _ _ _ E M)).
apply(YbrZ _ s u Big);[exact(YbrU _ _(YbrY(panSem.ffi s))p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma Ybrc input key args tail n:Ybra input tail n ->Ybra input(DecCall key One(strlit "alloc")args tail) (YE(DecCall key One(strlit "alloc")args tail)+(84+n)).
Proof.
intros Tail s M H;apply YaKp with(post:=Yad8 input);[exact M| |].
- intros ps p ret ls D;rewrite YeA in D;injection D as<- <- <-;split.
+intros r t k;exact(Yeg _ YaaX(Yh guestFn_alloc)84 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(YbrZ input s u H);[exact(YaMx(set_locals ls(dec_clock s))u v(proj1 M)E)|exact Sh].
- intros u ls Mu Hu;exact(Tail(set_locals ls u)Mu Hu).
Qed.
Lemma Ybrd input key tail n:Ybra input tail n ->Ybra input(Dec key One(panLang.Const(words.n2w 0))tail) (2+n).
Proof. intros Tail s M H r t k E G W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E G W);intros v _ u o j;exact(Tail(set_var key v s)M H o u j). Qed.
Lemma Ybre input:Ybra input(Yh guestFn_main) (Yaiq+1845).
Proof.
apply(Ybrb input 14 _ _ _ _ startup_host_checked checked_startup_prefix).
change(Ybra input Ya1n(2+(84+(2+(84+(1+(299+(2+(2+YbrN))))))))).
unfold Ya1n;apply Ybrc,Ybrc.
intros s M Big;apply(Yr7 _ _ _ 299(2+(2+YbrN))).
- exact(YaXG s(local_arg "z32") (panLang.Const(words.n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
pose proof(YbrZ input s u Big(YbrU _ _(YbrY(panSem.ffi s))_ clear_host_checked s u None M eq_refl E I)Sh)as Hu.
exact(Ybrd input _ _ _(Ybrd input _ _ _(fun st Map B=>YbrO input st YnX Map B))u(YI _ _ _ _ E M)Hu).
Qed.
End QaF6.
Module Quy.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT Qb4 QfS Qa39.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qd9 Qap Qt1.
Local Opaque Yi evaluate.
Import Qd9 Qhz QQ QfS QaF6 Qo8 QG QkF QbZ Qaz Qah.
Definition Ybrf:=1+(Yaiq+1845).
Lemma Ybrg {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->panSem.ffi t=panSem.ffi s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Import list.
Local Opaque Yqd guestAst Yaiq.
Lemma Ybrh input(s:state 64 HostMemory):mapped s ->Yad8 input s ->Qb4.Ybr s QG.entry_call Ybrf.
Proof.
intros M Big r t k E Good W;unfold QG.entry_call in E,W.
rewrite YaR in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),entry_declaration in E,W.
cbn[LENGTH MAP ZIP List.map]in E,W.
lazymatch type of W with context[if ?test then Some(Yqd,_)else None]=>destruct test eqn:Valid end;[|injection W as<-;change(1<=1+(Yaiq+1845));lia].
destruct(clock s=?0);[injection W as<-;change(1<=1+(Yaiq+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yqd,?st)]=>set(callee:=st)in*end.
destruct(evaluate(Yqd,callee))as[res u]eqn:Run.
destruct(YaB YE Yqd callee)as[j J];rewrite J in W.
assert(NT:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Ybre input callee M Big res u j Run NT J)as B.
destruct res as[exit|];[destruct exit|];injection W as<-;change(1+(j+0)<=1+(Yaiq+1845));lia.
Qed.
Theorem Ybri input out:1073741808<YyM input ->Yajs input out Ybrf.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Ybrg _ _ _ D)as Ffi.
assert(H:Yad8 input(set_clock k s0)).
{ unfold Yad8;change(panSem.ffi(set_clock k s0))with(panSem.ffi s0);rewrite Ffi;repeat split;[exact(YamI _ _ _ D)|exact Big]. }
exact(Ybrh input _ M H res t j E ltac:(intros ->;exact O)W).
Qed.
End Quy.
Module QaF7.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY.
Definition Ybrj:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*Ybrj.
End QaF7.
Module QaF8.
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
Import QU QdL QT QmX QaB QaZ.
Open Scope N_scope.
Import Qa6D.
Section MergeCursors.
Variables(i j:mlstring).
Definition Ybrk {F} (s:state 64 F)a b:=Ya s i a/\ Ya s j b.
Definition Ybrl {F} p:=forall(s t:state 64 F)a b,Ybrk s a b ->evaluate(p,s)=(None,t) ->Ybrk t(a+n2w 1)%w b \/Ybrk t a(b+n2w 1)%w.
Lemma Ybrm {F} p x y(s t:state 64 F)a b:framed_stride i p=Some x ->framed_stride j p=Some y ->Ybrk s a b ->evaluate(p,s)=(None,t) ->Ybrk t(a+n2w x)%w(b+n2w y)%w.
Proof.
intros X Y(A&B)E;pose proof(YasX i p x X s a A)as I;pose proof(YasX j p y Y s b B)as J;rewrite E in I,J;split;assumption.
Qed.
Lemma Ybrn {F} p:(framed_stride i p=Some 1/\ framed_stride j p=Some 0) \/ (framed_stride i p=Some 0/\ framed_stride j p=Some 1) ->@Ybrl F p.
Proof.
intros[(X&Y)|(X&Y)]s t a b Slots E;pose proof(Ybrm p _ _ s t a b X Y Slots E)as D;rewrite(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma Ybro {F} g p q:@Ybrl F p ->@Ybrl F q ->@Ybrl F(If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma Ybrp {F} p q:@Ybrl F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 -> @Ybrl F(Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(Ya2 _ _ _ _ E)as(u&Head&Tail).
destruct(P _ _ _ _ Slots Head)as[Step|Step];pose proof(Ybrm q 0 0 u t _ _ X Y Step Tail)as D;rewrite !(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma Ybrq {F} (s t:state 64 F)k v a b:k<>i ->k<>j ->Ybrk s a b ->Ybrk(set_var k v(set_locals(locals s)t))a b.
Proof.
intros I J(A&B);unfold Ybrk,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma Ybrr {F} (s t:state 64 F)k a b:k<>i ->k<>j ->Ybrk t a b ->Ybrk(YcU s t k)a b.
Proof. intros I J(A&B);split;apply Ycy;assumption. Qed.
Lemma Ybrs {F} k sh e p:k<>i ->k<>j ->@Ybrl F p ->@Ybrl F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(YdW _ _ _ _ _ _ E)as(v&u&V&Tail& ->).
assert(Inside:Ybrk(set_var k v s)a b)by exact(Ybrq s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply Ybrr;assumption.
Qed.
Lemma Ybrt {F} k sh fn args p:k<>i ->k<>j ->@Ybrl F p ->@Ybrl F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&_&_&_&Tail& ->).
destruct(P _ _ _ _(Ybrq s z k val a b I J Slots)Tail);[left|right];apply Ybrr;assumption.
Qed.
End MergeCursors.
Theorem Ybru {F}:@Ybrl(strlit "i")(strlit "j")F(snd Y35).
Proof.
do 2(apply Ybrs;[discriminate|discriminate|]).
apply Ybrt;[discriminate|discriminate|].
apply Ybrp;[|reflexivity|reflexivity].
apply Ybro;apply Ybrn;[left|right];split;reflexivity.
Qed.
End QaF8.
Module QaF9.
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
Import QdL QT.
Open Scope N_scope.
Import Qa6D QcW QaF8 QkH QaEz Qbt QJ QQ Qap QaR.
Definition Ybrv a b:exp 64:=Cmp Less(Var Local(strlit a))(Var Local(strlit b)).
Definition Ybrw(e:exp 64):=Cmp NotEqual(Const(n2w 0))e.
Definition Ybrx(p q:exp 64):=Op And[Ybrw p;Ybrw q].
Lemma Ybry {F} (s:state 64 F)p q w:eval s(Ybrx p q)=Some(ValWord w) ->w<>n2w 0 ->exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0/\ b<>n2w 0.
Proof.
cbn[Ybrx Ybrw eval extra.OPT_MMAP].
destruct(eval s p)as[[[a]| | ]|]eqn:P;try discriminate.
destruct(eval s q)as[[[b]| | ]|]eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=b))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as<-;reflexivity.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=a))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as<-;reflexivity.
Qed.
Definition Ybrz {F} (s:state 64 F):=Yva YeQ s(strlit "i")+Yva YeQ s(strlit "j").
Definition Ybs0:=2*(dimword 64-1).
Lemma Ybs1 {F} (s:state 64 F)w:eval s(fst Y35)=Some(ValWord w) ->w<>n2w 0 ->exists a b,Ybrk(strlit "i")(strlit "j")s a b/\ YeQ a<dimword 64-1/\ YeQ b<dimword 64-1.
Proof.
intros G Nz;destruct(Ybry s(Ybrv "i" "mid")(Ybrv "j" "right")w G Nz)as(x&y&X&Y&Nx&Ny).
destruct(Ya0S _ _ _ _ X Nx)as(a&A&I).
destruct(Ya0S _ _ _ _ Y Ny)as(b&B&J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.
Lemma Ybs2 {F} (s:state 64 F)a b:Ybrk(strlit "i")(strlit "j")s a b ->Ybrz s=YeQ a+YeQ b.
Proof.
intros(A&B);unfold Ybrz;rewrite(Yxd _ _ _ _ A),(Yxd _ _ _ _ B);reflexivity.
Qed.
Theorem Ybs3 {F} root(start:state 64 F)price:YbY root start(snd Y35)price ->YbY root start(YAu Y35) (row_cost Y35 price Ybs0).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>Ybs0-Ybrz st).
eapply N.le_trans with(m:=row_cost Y35 price(rank s));[|unfold row_cost,rank;nia].
eapply(Yn7 YE(fst Y35)(snd Y35) (fun st n=>reached root start(YAu Y35)st/\ mapped st/\ n=rank st)price); [|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u(Here&Map& ->)G NZ Fuel B Nt.
destruct(Ybs1 st v G NZ)as(a&b&Slots&I&J).
assert(Room:Ybrz st<Ybs0)by(rewrite(Ybs2 _ _ _ Slots);unfold Ybs0;lia).
split.
- intros h H;refine(Cost(dec_clock st)res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(YE5(snd Y35)eq_refl _ _ B)].
pose proof(Ybru(dec_clock st)u a b Slots B)as Step.
assert(Grow:Ybrz u=Ybrz st+1).
{ rewrite(Ybs2 _ _ _ Slots);destruct Step as[Step|Step];rewrite(Ybs2 _ _ _ Step).
- rewrite(YO0 a 1(dimword 64-1)I ltac:(vm_compute;reflexivity));lia.
- rewrite(YO0 b 1(dimword 64-1)J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(YI _ _ _ _ B Map)eq_refl).
Qed.
End QaF9.
Module QaFA.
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
Import QdL QT QmP.
Open Scope N_scope.
Import Qa6D QUO QaF8 QaEz Qbt QJ Qap QaR QaF9 Qkk Qbf QmP.
Definition Ybs4 g p:=match Ybqt p with|Some k=>match g with Cmp Less _ _=>YasY g p k|_=>Some((YE(While g p)+k)*Ybs0)end|None=>None end.
Definition Ybs5:=normal_quote_using Ybs4 YtL(snd YPP).
Lemma leaf_budget {F} root(start:state 64 F)p n:Ybqt p=Some n ->YbY root start p n.
Proof. intro C;exact(YMX root start _ _(Ybqu _ _)p n(YSD _)C). Qed.
Local Opaque YtL Ybqt.
Lemma Ybs6 {F} root(start:state 64 F)parts: (parts=Yb0Z \/parts=Yb0a) ->forall e,Ybs4(fst parts)(snd parts)=Some e ->YbY root start(YAu parts)(YE(YAu parts)+e).
Proof.
intros[Ei|Ej]e Q;subst parts;unfold Ybs4 in Q;destruct(Ybqt _)as[n|]eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with Ybqt(snd ?parts)=Some ?num=>eapply(Yasb(reached root start) (fst parts)(snd parts)num e)end;[intros;eapply reached_child;eassumption|exact Q|];exact(leaf_budget root start _ _ C).
Qed.
Lemma Ybs7 {F} root(start:state 64 F):forall e,Ybs4(fst Y35)(snd Y35)=Some e ->YbY root start(YAu Y35)(YE(YAu Y35)+e).
Proof.
intros e Q;unfold Ybs4 in Q;destruct(Ybqt(snd Y35))as[n|]eqn:C;[|discriminate].
change(Some((YE(YAu Y35)+n)*Ybs0)=Some e)in Q;injection Q as<-.
apply Ybs3;exact(leaf_budget root start _ _ C).
Qed.
Theorem Ybs8 {F} n:Ybs5=Some n -> @Yb7 F YE(snd YPP)n.
Proof.
intros Q s r t k M;refine(YVZ(snd YPP)s _ _(Ybqu _ _)_ _ _ Q _ r t k(reached_root _ _)M).
cbn[snd YPP Yb0Y YtH outer_loops List.nth Yh guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(Ybs7(snd YPP)s).
- exact(Ybs6(snd YPP)s Yb0Z(or_introl eq_refl)).
- exact(Ybs6(snd YPP)s Yb0a(or_intror eq_refl)).
Qed.
Definition Ybs9:=21778071765242379273892757087213689503233.
Example merge_pass_checked:Ybs5=Some Ybs9.
Proof. vm_compute;reflexivity. Qed.
End QaFA.
Module QaFB.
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
Import QU QdL QT.
Open Scope N_scope.
Import QaF8 QJ QaR.
Lemma YbsA {F} (s:state 64 F)k1 k2(x y v:word 64):Ya s k1 x ->Ya s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->eval s(Cmp Less(Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn[eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec(INT_MIN 64)(w2n x));[lia|];destruct(N.leb_spec(INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec(Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as<-;contradiction.
Qed.
End QaFB.
Module QaFC.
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
Import QdL QT.
Open Scope N_scope.
Import QaF8 QaEz QJ QaR Qa6D QbZ.
Definition YbsB:=match Ybqt Yb0d with Some cost=>cost|None=>0 end.
Example swap_checked:Ybqt Yb0d=Some YbsB.
Proof. vm_compute;reflexivity. Qed.
End QaFC.
Module Qyx.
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
Import QU QdL QT QaO.
Open Scope N_scope.
Import QaF8 QaEz QJ QQ Qap Qaz QaR Qa6D QaFA Qmv Qb4 QpF QbZ.
Definition YbsC:=Yh guestFn_sort_elems.
Definition YbsD:=match YbsC with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q))))))=>q|_=>Skip end.
Definition YbsE:=Seq(YAu YtH)YbsD.
Definition YbsF {F} p cost:=forall(s:state 64 F)n,mapped s ->Ya s(strlit "n")n ->w2n n<=4294967296 ->Ybr s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@YbsF F p price -> @YbsF F(Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P(set_var key v s)n M);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.
Definition YbsG:=match YbsC with Seq a _=>a|_=>Skip end.
Definition YbsH(o:option N):=match o with Some n=>n|None=>0 end.
Lemma YbsI:Ybqt YbsG=Some(YbsH(Ybqt YbsG)).
Proof. vm_compute;reflexivity. Qed.
Lemma input_prefix {F} a b k rest:Ybqt a=Some k ->framed(strlit "n")a=true -> @YbsF F b rest ->@YbsF F(Seq a b)(1+(k+rest)).
Proof.
intros Quote Frame Tail s n M Nn Size;apply Yr7.
- intros r t h;exact(leaf_budget a s a k Quote s r t h(reached_root _ _)M).
- intros u Run;apply(Tail u n(YI a s u None Run M));[exact(kept_word _ _ _ _ _ Frame Run Nn)|exact Size].
Qed.
End Qyx.
Module Ql4.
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
Import QT QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QuK Qqo Qi2 Qe4 QUO QJ QCo.
Definition YbsJ u d w:=YasZ(Yasi u d w)3(Yh guestFn_compute_state_root).
Lemma YbsK {F} root(start:state 64 F)u d w n:YbY root start(Yh guestFn_mpt_set)u ->YbY root start(Yh guestFn_mpt_root)d ->YbY root start(Yh guestFn_mpt_from_witness)w ->YbsJ u d w=Some n ->YbY root start(Yh guestFn_compute_state_root)n.
Proof.
intros U D W Q;refine(Yasc root start(Yasi u d w)3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold Yasi;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
{ apply bool_decide_spec in S;subst;intros[= <-];YaoW Decl "mpt_set" guestFn_mpt_set[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)]One U. }
destruct(bool_decide(f=strlit "mpt_root"))eqn:T.
{ apply bool_decide_spec in T;subst;intros[= <-];YaoW Decl "mpt_root" guestFn_mpt_root[(strlit "m",One);(strlit "out",One)]One D. }
destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:E.
{ apply bool_decide_spec in E;subst;intros[= <-];YaoW Decl "mpt_from_witness" guestFn_mpt_from_witness[(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)]One W. }
intros V;apply Ydy;exact(Yasl _ _ _ _ _ Decl V).
Qed.
Definition YbsL:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End Ql4.
Module Qk8.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 Qf4 Qkk Q5I Q6m QSV QUO Qak.
Definition YbsM msg incorporation f:=if bool_decide(f=strlit "process_message_call")then Some msg else if bool_decide(f=strlit "incorporate_tx_into_block")then Some incorporation else Yau4 Yau0 Y1I f.
Definition Y9i msg inc:=YasZ(YbsM msg inc)2 Yaf.
Local Opaque Yi Yin Yaf Yau4 Yau0 Y1I Yh YasZ.
Theorem YbsN {F} root(start:state 64 F)msg inc price:Y9i msg inc=Some price ->YbY root start(Yh guestFn_process_message_call)msg ->YbY root start Yin inc ->YbY root start Yaf price.
Proof.
intros Q Msg Build;apply(Yasc root start(YbsM msg inc)2);[|exact Q].
assert(Helpers:YhX root start(Yau4 Yau0 Y1I)).
{ intros f ps p sh n D P;apply Ydy;exact(Yau8 _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else Yau4 Yau0 Y1I f).
assert(Merge:YhX root start merge_calls).
{ unfold merge_calls;refine(Yaue root start _(strlit "incorporate_tx_into_block") []Yin One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Build. }
change(YhX root start(fun f=>if bool_decide(f=strlit "process_message_call")then Some msg else merge_calls f)).
refine(Yaue root start _(strlit "process_message_call") [(strlit "msg",One)] (Yh guestFn_process_message_call)One _ Merge _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Msg.
Qed.
End Qk8.
Module QaFD.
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
Import QU QdL QT Qdc.
Open Scope N_scope.
Import Qa6D Qdc.
Definition normal_finish {F} p(s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma YbsO {F} key e body(s:state 64 F)w:eval s e=Some(ValWord w) ->normal_finish body(set_var key(ValWord w)s) ->normal_finish(Dec key One e body)s.
Proof.
intros V(u&B);unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
match goal with|-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A(u&B);exists u;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma YbsP {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma YbsQ {F} key(s:state 64 F)n:Ya s(strlit "n")n ->Ya s key(n2w 0) ->evaluate(Yb0g key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn[Yb0g evaluate_body eval loc];rewrite Nn,Zero;cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YbsR {F} k e(s:state 64 F)old w:Ya s k old ->eval s e=Some(ValWord w) ->normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with|-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold Ya in*;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first[assumption|reflexivity].
Lemma YbsS {F} (s:state 64 F)i j:Ya s i(n2w 0) ->Ya s j(n2w 0) ->eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma YbsT {F} (s:state 64 F):Ya s(strlit "i")(n2w 0) ->Ya s(strlit "mid")(n2w 0) ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "right")(n2w 0) ->eval s(fst Y35)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst Y35)with(Op And[Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn[eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma YbsU {F} (s:state 64 F)n:Ya s(strlit "n")n ->Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->normal_finish(snd YPP)s.
Proof.
intros Nn Left Width;rewrite Yb0l;unfold Yb0h.
Ltac YbsV:=apply(YbsO _ _ _ _(n2w 0));[cbn[eval extra.OPT_MMAP];unfold Ya in*;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_|- _=>rewrite H end;reflexivity|].
YbsV;apply skip_prefix;[eapply(YbsQ _ _ n);[zero_slot|zero_slot]|].
YbsV;apply skip_prefix;[eapply(YbsQ _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with|-normal_finish _ ?st=>change(normal_finish(Dec(strlit "i")One(loc "left")(Dec(strlit "j")One(loc "mid")(Dec(strlit "k")One(loc "left") (Seq(YAu Y35)(Seq(YAu Yb0Z)(Seq(YAu Yb0a)Yb0m))))))st)end.
do 3(apply(YbsO _ _ _ _(n2w 0));[cbn[eval loc];zero_slot|]).
apply skip_prefix;[apply YbsP;apply YbsT;zero_slot|].
do 2(apply skip_prefix;[apply YbsP;apply YbsS;zero_slot|]).
apply(YbsR _ _ _(n2w 0)(n2w 0));[zero_slot|cbn[eval loc];zero_slot].
Qed.
End QaFD.
Module QaFE.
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
Import QU QdL QT Qdc.
Open Scope N_scope.
Import Qa6D Qdc QaFD.
Lemma YbsW n:clipped n(n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma YbsX {F} (s:state 64 F)n:Ya s(strlit "left")(n2w 0) ->Ya s(strlit "n")n ->eval s(fst YPP)=Some(ValWord(if(n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst YPP)with(Cmp Less(loc "left")(loc "n"));cbn[eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem YbsY {F} (s:state 64 F)n r t:Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n -> (n2w 0<n)%w=true ->evaluate(YAu YPP,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s)as fuel;revert s r t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s r t ->L Width Nn Pos E;unfold YAu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YbsX s n L Nn),Pos in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:C;[injection E as<- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(YbsU(dec_clock s)n Nn L Width)as(u&B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B)as Fuel;change(clock u<=clock s-1)in Fuel.
apply(IH(clock u)ltac:(lia)u r t eq_refl);try assumption.
- pose proof(Yb0o(dec_clock s)u _ _ _ L Width Nn B)as Next;rewrite !YbsW in Next;exact Next.
- exact(kept_word(strlit "width")(snd YPP)(dec_clock s)u _ eq_refl B Width).
- exact(kept_word(strlit "n")(snd YPP)(dec_clock s)u _ eq_refl B Nn).
Qed.
End QaFE.
Module QaFF.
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
Import QU QdL QT QmX.
Open Scope N_scope.
Import QaF8 QaEz Qbt QJ QQ Qap Qaz QaR Qa6D Qa6C QkH QaFA QaFB Qb4.
Definition halfword:N:=9223372036854775808.
Definition YbsZ {F} (s:state 64 F)n w l:=Ya s(strlit "n")n/\Ya s(strlit "width")w/\Ya s(strlit "left")l/\ w2n n<halfword/\0<w2n w<=halfword/\w2n l<=w2n n.
Lemma Ybsa {F} (s t:state 64 F)n w l bit:YbsZ s n w l ->eval s(fst YPP)=Some(ValWord bit) ->bit<>n2w 0 ->evaluate(snd YPP,dec_clock s)=(None,t) ->exists next,YbsZ t n w next/\w2n l<w2n next.
Proof.
intros(Nn&W&L&Size&Width&Range)G Nz Run.
assert(Less:w2n l<w2n n)by(apply(YbsA s _ _ l n bit L Nn);try assumption;change(INT_MIN 64)with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w))by(apply Yb0p;unfold halfword in*;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w))by(apply Yb0p;unfold halfword in*;lia).
exists next;split;[|lia];unfold YbsZ;split;[exact(kept_word(strlit "n")(snd YPP)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word(strlit "width")(snd YPP)(dec_clock s)t w eq_refl Run W)|].
split;[exact(Yb0o(dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition Ybsb:=row_cost YPP Ybs9 halfword.
Lemma Ybsc {F} (s:state 64 F)n w l:mapped s ->YbsZ s n w l ->Ybr s(YAu YPP)Ybsb.
Proof.
intros M H r t k E NT W;set(inv:=fun(st:state 64 F)d=>mapped st/\ exists left,YbsZ st n w left/\ d=halfword-w2n left).
eapply N.le_trans with(m:=row_cost YPP Ybs9(halfword-w2n l));[|unfold Ybsb,row_cost;nia].
eapply(Yn7 YE(fst YPP)(snd YPP)inv Ybs9); [|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u(Map&old&Inputs& ->)G NZ Fuel Run Good.
split.
- intros h Grade;exact(Ybs8 Ybs9 merge_pass_checked(dec_clock st)result u h Map Run Good Grade).
- destruct Inputs as(Nn&Wh&L&Size&Width&Range).
assert(Less:w2n old<w2n n)by(eapply YbsA;[exact L|exact Nn|change(INT_MIN 64)with halfword;lia|change(INT_MIN 64)with halfword;lia|exact G|exact NZ]).
destruct result as[exit|];[destruct exit|];try solve[lia].
+exfalso;assert(Free:Yb0T(snd YPP))by(rewrite Yb0l;unfold Yb0h;repeat first[apply Yb0V|apply Yb0W|solve[intros F0;apply YasW]|solve[intros F0;apply YE5;reflexivity]]).
exact(Free F _ _ Run).
+destruct(Ybsa st u n w old bit ltac:(repeat first[assumption|split])G NZ Run)as(next&Inputs&Grow).
exists(halfword-w2n next);split;[lia|split;[exact(YI _ _ _ _ Run Map)|exists next;auto]].
Qed.
End QaFF.
Module QaFG.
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
Import QU QdL QT Qdc.
Open Scope N_scope.
Import QaF8 QJ QQ Qaz QaR Qa6D QaFA Qmv Qb4 QpF QaFE QaFF QaFC QaFD.
Definition YWs(e:N):word 64:=n2w(2^e).
Lemma Ybsd e:e<=63 ->0<w2n(YWs e)<=halfword.
Proof.
intro Le;unfold YWs;rewrite w2n_n2w.
assert(B:2^e<=2^63)by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma Ybse e:(YWs e*n2w 2)%w=YWs(N.succ e).
Proof. unfold YWs;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition Ybsf:=2+(1+(Ybsb+YbsB)).
Lemma Ybsg {F} (s:state 64 F)n e:mapped s ->Ya s(strlit "width")(YWs e) ->Ya s(strlit "n")n ->w2n n<halfword ->e<=63 ->Ybr s(snd YtH)Ybsf.
Proof.
intros M Wh Nn Size Exp;rewrite Yb0e;intros r t k E NT W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as<-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(Yr7 st Yb0b Yb0d Ybsb YbsB).
- apply(Ybsc st n(YWs e)(n2w 0)M);unfold YbsZ,Ya,st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first[assumption|reflexivity|apply Ybsd;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget Yb0d z Yb0d YbsB swap_checked z res fin cost(reached_root _ _)_);exact(YI _ st _ _ Run M).
Qed.
Lemma Ybsh {F} (s:state 64 F)n w:Ya s(strlit "width")w ->Ya s(strlit "n")n ->eval s(fst YtH)=Some(ValWord(if(w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst YtH)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma Ybsi {F} (s t:state 64 F)n bit r:Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n ->eval s(fst YtH)=Some(ValWord bit) ->bit<>n2w 0 ->evaluate(snd YtH,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(Ybsh s n _ W Nn)in G;destruct((n2w 0<n)%w)eqn:Pos;[|injection G as<-;contradiction].
rewrite Yb0e in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals(locals s|+ (strlit "left",ValWord(n2w 0)))s)with st in E.
destruct(evaluate(Seq Yb0b Yb0d,st))as[res mid]eqn:Seq;injection E as<- _.
rewrite evaluate_eqn in Seq;cbn[evaluate_body]in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(Yb0b,st))as[out fin]eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(YbsY st n out fin);[| | |exact Pos|exact Pass];unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
subst;injection Seq as<- _;reflexivity.
Qed.
End QaFG.
Module QaFH.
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
Import QU QdL QT QmX.
Open Scope N_scope.
Import QaF8 QaEz Qbt QJ QQ Qap Qaz QaR Qa6D Qa6C QkH Qb4 QaFF QaFD QaFG QbZ.
Definition Ybsj:=row_cost YtH Ybsf 65.
Theorem Ybsk {F} (s:state 64 F)n e:mapped s ->Ya s(strlit "n")n ->Ya s(strlit "width")(YWs e) ->w2n n<halfword ->e<=64 ->Ybr s(YAu YtH)Ybsj.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun(st:state 64 F)d=>mapped st/\ Ya st(strlit "n")n/\ exists exp,exp<=64/\Ya st(strlit "width")(YWs exp) /\d=65-exp).
eapply N.le_trans with(m:=row_cost YtH Ybsf(65-e));[|unfold Ybsj,row_cost;nia].
eapply(Yn7 YE(fst YtH)(snd YtH)inv Ybsf); [|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u(Map&Nslot&exp&Bound&Width& ->)G Nz Fuel Run Good.
destruct(N.eq_dec exp 64)as[->|Ne].
{ change(YWs 64)with(n2w 0:word 64)in Width.
exfalso;apply Good;exact(Ybsi(dec_clock st)u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(Ybsg(dec_clock st)n exp Map Width Nslot Size ltac:(lia)res u h Run Good Grade).
- destruct res as[exit|];[destruct exit|];try solve[lia].
+exfalso;assert(Free:Yb0T(snd YtH))by(rewrite Yb0e;repeat first[apply Yb0V|apply Yb0W|solve[intros F0;apply YasW]|solve[intros F0;apply YE5;reflexivity]]).
exact(Free F _ _ Run).
+exists(65-N.succ exp);split;[lia|split;[exact(YI _ _ _ _ Run Map)|]].
split;[exact(kept_word(strlit "n")(snd YtH)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite<-Ybse;exact(Yb0f(dec_clock st)u(YWs exp)Width Run)|reflexivity]].
Qed.
Lemma Ybsl n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64))with 1%Z;unfold Zs.
destruct(N.leb_spec(INT_MIN 64)(w2n n))as[On|Off];[|change(INT_MIN 64)with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem Ybsm {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->Ya s(strlit "width")(n2w 1) ->Ybr s(YAu YtH)Ybsj.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases(w2n n)halfword)as[Small|Large].
- exact(Ybsk s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold YAu in W;rewrite YaR in W;cbn[work_layer]in W.
unfold Yan in W;rewrite(Ybsh s n _ Wh Nn),(Ybsl n Large)in W.
change(Some(YE(YAu YtH)+0)=Some k)in W;injection W as<-;unfold Ybsj,row_cost;lia.
Qed.
End QaFH.
Module QyD.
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
Import QU QdL QT Qdc.
Open Scope N_scope.
Import QaF8 QaEz Qbt QJ QQ Qap Qaz QaR Qa6D QaFA Qmv Qb4 QpF Qkk Qbf QaFD QaFG QbZ QaFH Qyx QAC.
Lemma Ybsn {F} (s:state 64 F):mapped s ->Ya s(strlit "width")(n2w 1) ->Ybr s(YAu YtH)Ybsj.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n"))as[v|]eqn:Nn;[destruct v as[a|fs|nm fs];[destruct a as[n];exact(Ybsm s n M Nn Wh)| |]|].
all:assert(G:eval s(fst YtH)=None)by(change(fst YtH)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite Wh,Nn;reflexivity).
all:intros r t k E Nt W;unfold YAu in W;rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W;rewrite G in W;change(Some(YE(YAu YtH)+0)=Some k)in W;injection W as<-;unfold Ybsj,row_cost;lia.
Qed.
Definition Ybso {F} p k:=@Yb7 F YE p k.
Lemma Ybsp {F}:@Ybso F(Dec(strlit "width")One(Const(n2w 1))YbsE) (2+(1+(Ybsj+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as<-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(Yr7 st(YAu YtH)YbsD Ybsj 3825909825659).
- apply Ybsn;[exact M|unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget YbsD u YbsD 3825909825659 _ u out fin cost(reached_root _ _)_).
+vm_compute;reflexivity.
+exact(YI _ st _ _ Run M).
Qed.
Lemma Ybsq {F} key sh e p cost:@Ybso F p cost -> @Ybso F(Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P(set_var key v s)o u h M).
Qed.
Lemma Ybsr {F} key sh f args p a b:YtL f=Some a ->@Ybso F p b -> @Ybso F(DecCall key sh f args p)(YE(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(YaiY _ _ _ _ _ _ _ s(fun _ _=>True)M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(Yaud _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P(set_var key v(set_locals(locals s)u))rr tt kk Map).
Qed.
Lemma Ybss {F} a b k rest:Ybqt a=Some k ->@Ybso F b rest ->@Ybso F(Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply Yr7.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk(reached_root _ _)M).
- intros u Run rr tt kk;exact(P u rr tt kk(YI a s u None Run M)).
Qed.
Definition Ybst:=normal_quote_using(fun(_:exp 64) (_:prog 64)=>Some((YE(YAu YtH)+Ybsf)*65))YtL YbsC.
Definition Ybsu:=YbsH Ybst.
Lemma Ybsv {F} p x y:@Ybso F p x ->x=y ->@Ybso F p y.
Proof. intros S<-;exact S. Qed.
Theorem Ybsw {F}:@Ybso F YbsC Ybsu.
Proof.
eapply Ybsv.
- unfold YbsC,Yh;cbn[guestFn_sort_elems body].
eapply Ybss;[exact YbsI|].
eapply Ybsr;[exact(ltac:(vm_compute;reflexivity):YtL(strlit "heap_mark")=Some 2)|].
eapply Ybsr;[exact(ltac:(vm_compute;reflexivity):YtL(strlit "alloc")=Some 84)|].
do 2 eapply Ybsq;exact(@Ybsp F).
- vm_compute;reflexivity.
Qed.
End QyD.
Module QaFI.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ QYI Qva QoB QrG QbQ Qbr.
Open Scope N_scope.
Definition Ybsx:=map strlit["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=YavT|+ (strlit "decode_witness_to_mpt",Yafn).
Definition Ybsy:=fold_left YRm Ybsx storage_seed.
Definition Ybsz:=YaN Ybsy(strlit "idx_start_storage").
Definition Ybt0:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque Yi YavT Yafn.
Lemma Ybt1 {F} root(s:state 64 F):YbY root s(Yh guestFn_decode_witness_to_mpt)Yafn ->YhX root s(YaN Ybsy).
Proof.
intro Paid;unfold Ybsy;apply(Ypn YRm(fun m=>YhX root s(YaN m)) (Yas3 root s)).
unfold storage_seed;apply(Y4w root s YavT(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One Yafn).
- intros f ps p sh n D Q;apply Ydy;exact(YavU _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:Ybsz=Some Ybt0.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybt2 {F} root(s:state 64 F):YbY root s(Yh guestFn_decode_witness_to_mpt)Yafn ->YbY root s(Yh guestFn_idx_start_storage)Ybt0.
Proof.
intro H;refine(Ybt1 root s H(strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)]_(Comb[One;One;One;One])_ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End QaFI.
Module QyU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ Qva QbQ Qbf.
Open Scope N_scope.
Import Qap QkR QaFI Qa5b Q50 Qyw QTu Qxe.
Example shared_index_matches:Ybt0=YatL.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YaN Yh YatL builder_table builder_work YauQ Yi Ybqy.
Lemma Ybt3 {F} root(s:state 64 F):YbY root s(Yh guestFn_decode_witness_to_mpt)Yafn ->YbY root s(Yh guestFn_update_builder_from_tx)builder_work.
Proof.
intro W;apply(@YQ3 F root s Yatq 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold Yatq in Q;destruct(decide _)as[->|Diff].
- apply(f_equal(fun x:option N=>match x with Some j=>j|None=>0 end))in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;rewrite<-shared_index_matches;exact(Ybt2 root s W).
- apply Ydy;exact(Yats _ _ _ _ _ D Q).
Qed.
Lemma Ybt4 {F} root(s:state 64 F):YbY root s(Yh guestFn_decode_witness_to_mpt)Yafn ->YbY root s(Yh guestFn_incorporate_tx_into_block)Ybqy.
Proof.
intro H;apply(@YMX F root s(YaEC YE) (Ybqw builder_work YauQ));[|apply YSD|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold Ybqw in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact(Ybt3 root s H).
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;apply Ydy,YauS.
Qed.
End QyU.
Module QaFJ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Import HostMemory.
Import FrameIterationWork.
Definition Ybt5:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.
Definition Ybt6:N:=112052740678870718062193846407235022536971757730758224706204111040471291219442777.
End QaFJ.
Module QaFK.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Import HostMemory.
Import FrameIterationWork.
Import Qva.
Definition Ybt7:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End QaFK.
Module QyR.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 Qkk QyM.
Import HostMemory.
Import FrameIterationWork.
Import Qyx Ql4 Qk8 Qyw QyD Qva QaFJ QaFK.
Definition Ybt8:=YbsH(Yaub Ybsu).
Example counted_access_checked:Yaub Ybsu=Some Ybt8.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybqv Ybt7 YbsL Ybt8 YbsJ Y9i Ybqy Ybt5.
End QyR.
Module QaFL.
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
Import QT QN QU Qj4 QbL QfD Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ QfD.
Import QaAB QRC Qex FrameIterationWork Qa4 Qwz QJ.
Definition Ybt9(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=match YaTB leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition YbtA(b:word 8):=match Yge(w2w b)dispatcher with Some(_,Some leaf)=>Ybt9 Yi leaf|_=>None end.
Lemma YbtB tab leaf w:Ybt9 tab leaf=Some w ->exists f p,leaf=Ykl f/\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold Ybt9;destruct(YaTB leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YbtC {F} (s t:state 64 F)b w j n:mapped s ->Yaz5 s ->YbtA b=Some w ->Ye5 s n ->Ys0(dec_clock s)t(opcode_returned b j) ->exists m,Ye5 t m/\m+w2n w<=n.
Proof.
intros M Layout Q Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(Yayl s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaH s ev rec tail)by(repeat split;assumption).
unfold YbtA in Q;destruct(Yge(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YbtB _ _ _ Q)as(f&p&Leaf&L&Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(YlE _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(YaT6 _ _ entry z rv(proj1 M)L Run)as(v&u&Body&Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Yte s st _ _ _ eq_refl Ch)as(Cs&Before);destruct(YbUd p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch)Body)as(Cu&Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(Yte u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et&Ct&Next) &After).
exists(Yg1 t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFL.
Module QL3.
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
Import QT QN QU Qj4 QbL QfD Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QbK Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ QfD.
Import QRC Qex FrameIterationWork Qa4 QJ.
Import QaAH QaFL QL2 QbJ Qf6 Qa61.
Lemma YbtD {F} f b(s t:state 64 F)tag val:lookup_code(code s)f(@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->evaluate(Ykl f,s)=(Some(Exception tag val),t) ->exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\Yx t=Yx u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[Ykl evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma YbtE {F} (s t:state 64 F)ev rec tail b w tag err:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->Ya s(strlit "op")(w2w b) ->YbtA b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->YbVE s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold YbtA in Q.
destruct(Yge(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YbtB _ _ _ Q)as(f&p&Leaf&L&Paid).
destruct(YlE _ _ _ R s Op)as(_&Route&_);rewrite Route,Leaf in Run.
rewrite<-(proj1 M)in L;destruct(YbtD _ _ _ _ _ _ L Run)as(u&Body&Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(Yte s en _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbVG p w Paid Pos en u ev rec tail tag err M Ce Place Body)as(Cu&Debit).
destruct(YbVF u t ev rec tail Same Cu)as(Ct&End).
change(Ygv en ev rec)with(Ygv s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem YbtF {F} (s t:state 64 F)b w n:mapped s ->empty_word s ->Yaz5 s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygv s ev rec=1) ->YbtA b=Some w ->0<w2n w ->Ye5 s n ->Yayo(dec_clock s)t b ->exists m,Ye5 t m/\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot(pc&u&z&exn&Run&Handler&End).
destruct(Yayl s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaH s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Yte s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(YbtE en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run)as(Cz&Debit).
change(Ygv en ev rec)with(Ygv s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(YtR _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yie caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(Yte z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yaz9 inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(Ygv inner ev rec)with(Ygv z ev rec)in Pay.
destruct(Yte fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(Yg1 t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QL3.
Module Qx2.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ.
Import Qex FrameIterationWork Qa4 Qyj QJ.
Import QaFL.
Import SourceSemantics.
Definition YbtG b:=match YbtA b with Some w=>0<? w2n w|None=>false end.
Definition YQP e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>YbtG b=false end/\Yayw e.
End Qx2.
Module QaFM.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QFz QFp Qao.
Definition YbtH {F} (s t:state 64 F)ev rec tail(r:option(result 64)):Prop:=match r with|None=>YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail) |Some(Exception tag err)=>tag=strlit "EvmErr" ->Yx t=Yx s|_=>True end.
Theorem YbtI {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->YbtH s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_word")=Some([(strlit "w",One)],(Yh guestFn_stack_push_word,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as<- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_&&_)%bool in Outer;[|injection Outer as<- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as<- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_word))in Outer;cbn[Yh guestFn_stack_push_word body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(Yte s x ev rec tail eq_refl Ch)as(Cx&W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x))as[[out|]u]eqn:Push;pose proof(YbVc x u ev rec tail args _ M Cx Place(YbVe s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as<- <-;exact I].
+exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(Ynh p eq_refl _ _ _ Push)end.
+injection Outer as<- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as<- <-;exact I].
destruct(negb _)in Outer;[injection Outer as<- <-;exact I|];injection Outer as<- <-;destruct Eff as(Cu&Bound).
split;[exact(proj1(Yte u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(Yg1 u((ev,rec)::tail)<=Yg1 s((ev,rec)::tail));lia].
Qed.
End QaFM.
Module QaFN.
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
Import QT QN Qj4 QbL QcG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QcG QFz QFp Qao QaFM.
Definition YbtJ cond lhs rhs:prog 64:=If cond(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma YbtK {F} (s t:state 64 F)ev rec tail cond lhs rhs r:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(YbtJ cond lhs rhs,s)=(r,t) ->YbtH s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn[YbtJ evaluate_body]in R.
destruct(eval s cond)as[[[w]| | ]|];try solve[injection R as<- <-;exact I].
destruct(negb _)in R;[exact(YbVc s t ev rec tail lhs r M Ch P Lay R)|exact(YbVc s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem YbtL {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->YbtH s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_bool")=Some([(strlit "b",One)],(Yh guestFn_stack_push_bool,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as<- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_&&_)%bool in Outer;[|injection Outer as<- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as<- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_bool))in Outer;cbn[Yh guestFn_stack_push_bool body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(Yte s x ev rec tail eq_refl Ch)as(Cx&W).
lazymatch type of Outer with context[evaluate(If ?g(Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(YbtJ g lhs rhs,x))as[[out|]u]eqn:Push;change(evaluate(YbtJ g lhs rhs,x))with(evaluate(If g(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x))in Push;rewrite Push in Outer;pose proof(YbtK x u ev rec tail g lhs rhs _ M Cx Place(YbVe s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as<- <-;exact I].
+exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(YiD p eq_refl _ _ _ Push)end.
+injection Outer as<- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as<- <-;exact I].
destruct(negb _)in Outer;[injection Outer as<- <-;exact I|];injection Outer as<- <-;destruct Eff as(Cu&Bound).
split;[exact(proj1(Yte u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(Yg1 u((ev,rec)::tail)<=Yg1 s((ev,rec)::tail));lia].
Qed.
End QaFN.
Module QaFO.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ QaAB Qbb QaFN QFz QaFM.
Definition YbtM f args q:=Seq(Call(Some(None,None))f args)q:prog 64.
Definition YbtN(p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) |p=YbtM(fst v)(fst(snd v))(snd(snd v))}:=match p as z return option {v|z=YbtM(fst v)(fst(snd v))(snd(snd v))} with|Seq(Call(Some(None,None))f args)q=>Some(exist _(f,(args,q))eq_refl) |_=>None end.
Definition YbtO f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition YbtP p:=match YbtN p with|Some(exist _(f,(_,q))_)=>YbtO f&&cap_check YbUZ[]YbUX q|None=>false end.
Definition YbtQ(r:option(result 64)):=match r with|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma YbtR {F} p(s t:state 64 F)ev rec tail r:YbtP p=true ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(p,s)=(r,t) ->YbtQ r ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Proof.
unfold YbtP;destruct(YbtN p)as[[[f[args q]]Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as[PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn[YbtM evaluate_body fst snd]in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None))f args:prog 64)in*;destruct(evaluate(c,s))as[[out|]u]eqn:P.
- injection Run as<- <-;destruct out;cbn[YbtQ]in Seen;try contradiction.
+exfalso;exact(Ynh c eq_refl _ _ _ P).
+assert(Same:Yx u=Yx s).
{ unfold YbtO in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(YbVc s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(YbtI s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(YbtL s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(Yte _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:YaH u ev rec tail/\Yg1 u((ev,rec)::tail)<=Yg1 s((ev,rec)::tail)).
{ unfold YbtO in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(YbVc s u ev rec tail args _ M Ch Place Layout P).
- exact(YbtI s u ev rec tail args _ M Ch Place Layout P).
- exact(YbtL s u ev rec tail args _ M Ch Place Layout P). }
exact(YbTL ev rec tail _ YbUZ YbUX Place YbUY(YbUa _ _ _ _ Place)q[]Finish u t r(YI _ _ _ _ P M) (fun k In=>False_rect _ In)Bound Run).
Qed.
End QaFO.
Module QaFP.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QFz QFp QaFO Qbc.
Fixpoint computed_push_suffix(p:prog 64):bool:=match p with|Dec _ _ _ q=>computed_push_suffix q|DecCall _ _ f _ q=>arithmetic_reader 5 f&&computed_push_suffix q|_=>YbtP p end.
Lemma YbtS {F} p:computed_push_suffix p=true ->forall(s t:state 64 F)ev rec tail r,mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(p,s)=(r,t) ->YbtQ r ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Proof.
induction p;cbn[computed_push_suffix];try solve[intros;eapply YbtR;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(Yte st x _ _ _ eq_refl Ch)as(Cx&Before);destruct(IHp Q x u ev rec tail _ M Cx Place(YbVe st x _ _ _ eq_refl Layout)B Seen)as(Cu&Bound)end.
lazymatch goal with|-YaH ?last _ _ _/\ _=>destruct(Yte u last _ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia]end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as[Read Next].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
assert(Mem:Yx u=Yx st)by(exact(Yb3 5 _ Read _ _ _ _ L _ _ o(proj1 M:code(set_locals ls(dec_clock st))=Yi)B)).
destruct(Yte st u _ _ _ Mem Ch)as(Cu&Before).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
+destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(Yte u x _ _ _ eq_refl Cu)as(Cx&Enter);destruct(IHp Next x y ev rec tail _(YI _ _ _ _ B M:mapped x)Cx Place(YbVe st x _ _ _ Mem Layout)Y Seen)as(Cy&Bound)end.
lazymatch goal with|-YaH ?last _ _ _/\ _=>destruct(Yte y last _ _ _ eq_refl Cy)as(Ct&Eq);split;[exact Ct|lia]end.
+injection E as<- <-;lazymatch goal with|-YaH ?last _ _ _/\ _=>destruct(Yte u last _ _ _ eq_refl Cu)as(Ct&Eq);split;[exact Ct|lia]end.
Qed.
End QaFP.
Module QaFQ.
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
Import QT QN Qj4 QbL QfD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Q2k Qbm QBC QwZ QfD Qbb QaFP QaFO QFp QFz QaAG QaAH.
Definition YbtT p:=match YaTD p with|Some(exist _(w,q)_)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma YbtU {F} q w(s paid t:state 64 F)ev rec tail rv r:computed_push_suffix q=true ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(Yh guestFn_charge_gas,set_locals(FEMPTY|+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->evaluate(q,set_locals(locals s)paid)=(r,t) ->YbtQ r ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+w2n w<=Yg1 s((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yte s entry _ _ _ eq_refl Ch)as(Ce&Before).
destruct(YbNf entry paid ev rec tail w rv M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVf entry paid ev rec tail rv(proj1 Ce) (YbVe s entry _ _ _ eq_refl Layout)Pay)as Lp.
set(x:=set_locals(locals s)paid)in*.
destruct(Yte paid x _ _ _ eq_refl Cp)as(Cx&Wx).
destruct(YbtS q Q x t ev rec tail r(YI _ _ _ _ Pay M:mapped x)Cx Place(YbVe paid x _ _ _ eq_refl Lp)Rest Seen)as(Ct&Bound);split;[exact Ct|lia].
Qed.
Theorem YbtV {F} p w(s t:state 64 F)ev rec tail ret:YbtT p=Some w ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+w2n w<=Yg1 s((ev,rec)::tail).
Proof.
unfold YbtT;destruct(YaTD p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]M Ch Place Layout R;rewrite Eq in R.
destruct(YaSx _ _ _ _ _ q s t ret(proj1 M) (YaTE w)R)as(v&paid&Pay&Rest).
exact(YbtU q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem YbtW {F} p w(s t:state 64 F)ev rec tail err:YbtT p=Some w ->0<w2n w ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbVE s t ev rec tail.
Proof.
unfold YbtT;destruct(YaTD p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=YaTE w);rewrite<-(proj1 M)in L.
destruct(YbVC _ _ _ _ _ _ s t _ err L R)as[(u&Failed&End)|(v&paid&Pay&Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(YbVF s t _ _ _(eq_trans End(YbNh st u _ err(proj1 M)Failed))Ch)end.
- destruct(YbtU q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl)as(Ct&Bound).
assert(B:Ygv s ev rec<=1)by(unfold Ygv;destruct(_&&_)%bool;lia);split;[exact Ct|lia].
Qed.
End QaFQ.
Module QaFR.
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
Import QT QN Qa1 Qam Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab QbN Qa3 Qa2j QaA7 QaA6 Qe8 Qbm QwZ Qc2 Qbb QFz Ql3.
Lemma YbtX {F} (s t:state 64 F)sp ret:eval s(Ybb(strlit "ev")16)=Some(ValWord sp) ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Body&_).
change(eval s(Ybb(strlit "ev")16)=Some v)in Read;rewrite Stack in Read;injection Read as<-.
destruct(YOc _ _ _ _ _ _ _ Body)as(Guard&_).
destruct(N.eq_dec(w2n sp)0)as[Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change(Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64))in Guard;discriminate Guard.
Qed.
Theorem YbtY {F} (s t:state 64 F)ev rec tail v:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->YUs t ev rec tail.
Proof.
intros M Ch Place(base&sp&cap&Region&B&S&C&Height&Range&Arena)Run.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycn _ _ _ M(proj1 Place));vm_compute;congruence).
pose proof(Ye4 _ ev 16 sp(proj1 Ch)D S)as Read.
pose proof(YbtX s t sp v Read Run)as Pos.
destruct(YFR s t ev sp v(proj1 Ch)Read Run)as(Gl&New&Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold Yl;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold Yl;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in*;rewrite Gl;exact Arena.
Qed.
End QaFR.
Module QaFS.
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
Import QT QN Qax Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 QHJ Qbm QwZ QaAB Qbb QFz.
Import QaFQ QaFR QFp QaAG QlM QaAH.
Fixpoint pop_push_charge p:=match p with|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then pop_push_charge q else None|Seq _ _=>YbtT p|_=>None end.
Theorem YbtZ {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F)ev rec tail ret,mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+w2n w<=Yg1 s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(YbtV _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&L&Pop&End& ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YGv L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Yte start st _ _ _ eq_refl Ch)as(Cs&Initial);destruct(YbUb st z ev rec tail _ M Cs Place Pop)as(Cz&After);pose proof(YbtY st z ev rec tail _ M Cs Place(YbVe start st _ _ _ eq_refl Layout)Pop)as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(Yte z st _ _ _ eq_refl Cz)as(Ce&Enter);destruct(IHp Q st u ev rec tail _(YI _ _ _ _ Pop M)Ce Place(YbVe z st _ _ _ eq_refl Lz)End)as(Cu&Paid)end.
lazymatch goal with|-YaH ?last _ _ _/\ _=>destruct(Yte u last _ _ _ eq_refl Cu)as(Cf&Final);split;[exact Cf|lia]end.
Qed.
Theorem Ybta {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail err,mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbVE s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(YbtW _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yh guestFn_stack_pop,(FEMPTY,YbUQ))).
{ unfold lookup_code;rewrite(proj1 M),YGv;match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YbVB _ _ _[]_ _ _ _ start fin[] (strlit "EvmErr")err eq_refl L Run)as[(u&Bad&End)|(v&u&z&Pop&Body&End)].
+lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YQ0 st u(strlit "EvmErr")err(proj1 M)Bad)as Same end.
exact(YbVF start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Yte start st _ _ _ eq_refl Ch)as(Cs&W);destruct(YbUb st u ev rec tail v M Cs Place Pop)as(Cu&EqW);pose proof(YbVD st u ev rec tail v M Cs Place Pop)as Bit;pose proof(YbtY st u ev rec tail v M Cs Place(YbVe start st _ _ _ eq_refl Layout)Pop)as Lu;change(Ygv st ev rec)with(Ygv start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Yte u st _ _ _ eq_refl Cu)as(Ce&Enter);destruct(IHp Q Pos st z ev rec tail err(YI _ _ _ _ Pop M)Ce Place(YbVe u st _ _ _ eq_refl Lu)Body)as(Cz&Paid);change(Ygv st ev rec)with(Ygv u ev rec)in Paid end.
destruct(YbVF z fin ev rec tail End Cz)as(Cf&Final).
split;[exact Cf|lia].
Qed.
End QaFS.
Module Q87.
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
Import QT QN QU Qj4 QbL QfD Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QbK Qab Qxn QbN Qa3 Qf6 Qa2j QaA7 QaA6 Qbm QwZ QfD.
Import QRC Qex FrameIterationWork Qa4 Qwz QJ.
Import QaFS QFp QFz.
Definition Ybtb {F} (s:state 64 F):=forall ev rec tail,YaH s ev rec tail ->YUs s ev rec tail.
Definition push_leaf(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=match YaTB leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition Ybtc(b:word 8):=match Yge(w2w b)dispatcher with Some(_,Some leaf)=>push_leaf Yi leaf|_=>None end.
Lemma Ybtd tab leaf w:push_leaf tab leaf=Some w ->exists f p,leaf=Ykl f/\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(YaTB leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ybte {F} (s t:state 64 F)b w j n:mapped s ->Yaz5 s ->Ybtb s ->Ybtc b=Some w ->Ye5 s n ->Ys0(dec_clock s)t(opcode_returned b j) ->exists m,Ye5 t m/\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(Yayl s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaH s ev rec tail)by(repeat split;assumption).
unfold Ybtc in Q;destruct(Yge(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybtd _ _ _ Q)as(f&p&Leaf&L&Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(YlE _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(YaT6 _ _ entry z rv(proj1 M)L Run)as(v&u&Body&Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Yte s st _ _ _ eq_refl Ch)as(Cs&Before);destruct(YbtZ p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch) (YbVe s st _ _ _ eq_refl(Operands _ _ _ Ch))Body)as(Cu&Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(Yte u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et&Ct&Next) &After).
exists(Yg1 t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
Import QL3 Qa61 QaAH QbJ QL2.
Lemma Ybtf {F} (s t:state 64 F)ev rec tail b w err:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->Ya s(strlit "op")(w2w b) ->Ybtc b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbVE s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold Ybtc in Q.
destruct(Yge(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybtd _ _ _ Q)as(f&p&Leaf&L&Paid).
destruct(YlE _ _ _ R s Op)as(_&Route&_);rewrite Route,Leaf in Run.
rewrite<-(proj1 M)in L;destruct(YbtD _ _ _ _ _ _ L Run)as(u&Body&Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(Yte s en _ _ _ eq_refl Ch)as(Ce&W).
destruct(Ybta p w Paid Pos en u ev rec tail err M Ce Place(YbVe s en _ _ _ eq_refl Operands)Body)as(Cu&Debit).
destruct(YbVF u t ev rec tail Same Cu)as(Ct&End).
change(Ygv en ev rec)with(Ygv s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem Ybtg {F} (s t:state 64 F)b w n:mapped s ->empty_word s ->Yaz5 s ->Ybtb s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygv s ev rec=1) ->Ybtc b=Some w ->0<w2n w ->Ye5 s n ->Yayo(dec_clock s)t b ->exists m,Ye5 t m/\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot(pc&u&z&exn&Run&Handler&End).
destruct(Yayl s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaH s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Yte s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(Ybtf en z ev rec tail b w exn M Ce Layout(YbVe s en _ _ _ eq_refl(Operands _ _ _ Ch))eq_refl Q Pos Run)as(Cz&Debit).
change(Ygv en ev rec)with(Ygv s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(YtR _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yie caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(Yte z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yaz9 inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(Ygv inner ev rec)with(Ygv z ev rec)in Pay.
destruct(Yte fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(Yg1 t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Q87.
Module Qx5.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ.
Import Qex FrameIterationWork Qa4 QJ.
Import SourceSemantics.
Import Q87.
Definition Ybth b:=match Ybtc b with Some w=>0<? w2n w|None=>false end.
Definition YQ2 e:=match e with opcode_failed b _ _|opcode_returned b _=>Ybth b|_=>false end.
End Qx5.
Module QaFT.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields Qaa.
Import alignment.
Import QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qjs Qbm QwZ Qbb QFz QME Qad Qom QM9 QoS QaFO QFp.
Lemma Ybti {F} (s t:state 64 F)ev rec tail:globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)=Yg1 s((ev,rec)::tail) /\YUs t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(YbUT ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
destruct Ch as(Ev&Cur&Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(Yay5 s t ev rec _ _ Chain(fun f I=>proj2(Cells f I))W).
- split;[exact(Y6W s t _ _ Cells W)|apply(YbVd s t _ _ _ G);[|exact Layout]].
pose proof(proj1(Yaz7 _ _ _ Place))as Room;destruct Place as(_&Low&_);intros i In;unfold Yl;apply W;destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
Qed.
Theorem Ybtj {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YRP,s)=(Some(panSem.Return ret),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(YbVp s t hp n ret M Hp Cap N Run)as(x&last&Mx&Mem&G&Mk&Tmp&Len&Fit&R&End).
destruct(YbVr x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u&z&Mu&Gu&Outside&Push&Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(Ybti s u ev rec tail Globals Keep Ch Place Layout)as(Cu&Eq&Lu).
destruct(YbtR YSV u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push I)as(Cz&Bound).
destruct(Yte z t _ _ _(eq_trans End Last)Cz)as(Ct&Final);split;[exact Ct|lia].
Qed.
End QaFT.
Module QaFU.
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
Import QT QN QU Qj4 QbL QfD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Q2k Qbm QBC QwZ QfD Qbb QjF QFz QME Qad QFp QaFT.
Theorem Ybtk {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(panSem.Return ret),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+w2n(YbVg n)<=Yg1 s((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YbVh s n N)in Run.
destruct(YaSx _ _ _ _ _ _ s t ret(proj1 M) (YaTE(YbVg n))Run)as(v&paid&Pay&Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(Yte s entry _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbNf entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVf entry paid _ _ _ _(proj1 Ce)(YbVe s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YI6 entry paid ev v(proj1 Ce)Pay)as(G&_).
set(x:=set_locals(locals s)paid)in Tail.
destruct(Yte paid x _ _ _ eq_refl Cp)as(Cx&Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(Ybtj x t ev rec tail hp n ret(YI _ _ _ _ Pay M)Cx Place(YbVe paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct&Bound);split;[exact Ct|lia].
Qed.
End QaFU.
Module Q0W.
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
Import QT QN QU Qj4 QbL Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ Qbb.
Definition Ybtl(b:N):exp 64:=if b=?95 then Const(n2w 0)else Op Sub[Var Local(strlit "op");Const(n2w 95)].
Definition push_leaf b:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "op_push")[Ybtl b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=match Yge(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition Ybtm:=List.map N.of_nat(List.seq 95 33).
Example reflected_push_routes:List.map routed_leaf Ybtm=List.map(fun b=>Some(push_leaf b))Ybtm.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybtn {A B} (f g:A->B)xs x:List.map f xs=List.map g xs ->List.In x xs ->f x=g x.
Proof. induction xs as[|y ys IH];cbn;[tauto|];intros Eq[<-|In];injection Eq as H T;[exact H|exact(IH T In)]. Qed.
Lemma Ybto b:95<=b<=127 ->routed_leaf b=Some(push_leaf b).
Proof.
intros Range;apply(Ybtn _ _ _ _ reflected_push_routes).
unfold Ybtm;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma Ybtp {F} (s:state 64 F)b:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->eval s(Ybtl b)=Some(ValWord(n2w(b-95))).
Proof.
intros Range O;unfold Ybtl;destruct(b=?95)eqn:E.
- apply N.eqb_eq in E;subst;reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 95)%w)=Some(ValWord(n2w(b-95)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 95:word 64)%w)Ybtm=List.map(fun i:N=>w2n(n2w(i-95):word 64))Ybtm)by(vm_compute;reflexivity).
assert(In:List.In b Ybtm)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(Ybtn _ _ _ _ Table In).
Qed.
End Q0W.
Module Q23.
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
Import QT QN QU Qj4 QbL Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QFz QME Qad QFp QaFU Q0W.
Definition push_locals(n:word 64):=FEMPTY|+ (strlit "nbytes",ValWord n).
Lemma Ybtq n:lookup_code Yi(strlit "op_push")[ValWord n]=Some(Yh guestFn_op_push,(push_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_push")=Some([(strlit "nbytes",One)],(Yh guestFn_op_push,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma Ybtr {F} b(s t:state 64 F)rv:95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(push_leaf b,s)=(Some(panSem.Return rv),t) ->exists v u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(panSem.Return v),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(Ybtp s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite Ybtq in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _<-|discriminate Run].
repeat eexists.
Qed.
Theorem Ybts {F} b(s t:state 64 F)ev rec tail hp rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+w2n(YbVg(n2w(b-95)))<=Yg1 s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(Ybtr b s t rv Range(proj1 M)O Run)as(v&u&Call&End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Yte s entry _ _ _ eq_refl Ch)as(Ce&We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(Ybtk entry u ev rec tail hp _ v M Ce Place(YbVe s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu&D).
destruct(Yte u t _ _ _ End Cu)as(Ct&Wt);split;[exact Ct|lia].
Qed.
End Q23.
Module QaFV.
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
Import QT QN QU Qj4 QbL Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QFz QME Qad.
Import Parameters.
Import Q23 Qar.
Lemma Ybtt {F} (s:state 64 F)ev rec tail:YZ s ->YUs s ev rec tail ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy/\w2n Yy<=w2n rec.
Proof.
intros(hp&fp&sp& (Hp&Fp&Sp) &Base&Cap&Low&Frame&Scratch&Align) (_&_&_&_&_&_&_&_&_&fp' &sp' &Fp' &Sp' &Bound).
rewrite Fp in Fp';injection Fp' as<-;exists hp;split;[exact Hp|change(w2n hp<=scratchStart/\scratchStart<=w2n rec);lia].
Qed.
Theorem Ybtu {F} b(s t:state 64 F)ev rec tail rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->YZ s ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+w2n(YbVg(n2w(b-95)))<=Yg1 s((ev,rec)::tail).
Proof.
intros Byte Op M Ch Place Layout Arenas Run;destruct(Ybtt s ev rec tail Arenas Layout)as(hp&Hp&Cap&Low).
exact(Ybts b s t ev rec tail hp rv Byte Op M Ch Place Layout Hp Cap Low Run).
Qed.
End QaFV.
Module QaFW.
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
Import QT QN QU Qj4 QbL Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QFz QME.
Import Parameters.
Import Qar QaFV Q0W.
Definition Ybtv(b:N):N:=if b=?95 then 2 else 3.
Lemma Ybtw b:95<=b<=127 ->w2n(YbVg(n2w(b-95)))=Ybtv b.
Proof.
intros Range.
assert(Table:List.map(fun i=>w2n(YbVg(n2w(i-95))))Ybtm=List.map Ybtv Ybtm)by(vm_compute;reflexivity).
apply(Ybtn _ _ _ _ Table);apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Theorem Ybtx {F} b(s t:state 64 F)ev rec tail rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->YZ s ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)+Ybtv b<=Yg1 s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Layout Arenas Run;rewrite<-(Ybtw b Range).
exact(Ybtu b s t ev rec tail rv Range O M Ch Place Layout Arenas Run).
Qed.
End QaFW.
Module QaFX.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ.
Import QRC Qex FrameIterationWork Qa4 QJ.
Import QFp Q87 QaFW Qar.
Theorem Ybty {F} (s t:state 64 F)b j n:mapped s ->Yaz5 s ->Ybtb s ->YZ s ->95<=w2n b<=127 ->Ye5 s n ->Ys0(dec_clock s)t(opcode_returned b j) ->exists m,Ye5 t m/\m+Ybtv(w2n b)<=n.
Proof.
intros M Layout Operands Arenas Range Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(Yayl s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaH s ev rec tail)by(repeat split;assumption).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(Yte s entry _ _ _ eq_refl Ch)as(Ce&Before).
assert(Op:Ya entry(strlit "op")(n2w(w2n b)))by reflexivity.
destruct(Ybtx(w2n b)entry z ev rec tail rv Range Op M Ce(Layout _ _ _ Ch) (YbVe s entry _ _ _ eq_refl(Operands _ _ _ Ch))Arenas Run)as(Cz&Pay).
destruct(Yte z t _ _ _(f_equal(@Yx F)End)Cz)as((Et&Ct&Next) &After).
exists(Yg1 t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFX.
Module QaFY.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ.
Import Qex FrameIterationWork Qa4 QJ.
Import SourceSemantics.
Definition Ybtz(b:word 8):bool:=(95<=?w2n b) && (w2n b<=?127).
Lemma Ybu0 b:Ybtz b=true ->95<=w2n b<=127.
Proof. unfold Ybtz;rewrite Bool.andb_true_iff,!N.leb_le;auto. Qed.
End QaFY.
Module QaFZ.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT Qo3.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAE.
Fixpoint excludes_evm_call(depth:nat) (f:funname):bool:=match depth with O=>false|S d=>match FLOOKUP Yi f with Some(_,(p,_))=>avoids_exception(strlit "EvmErr")(excludes_evm_call d)p|None=>false end end.
Lemma Ybu1 {F} depth f(vs:list(panSem.v 64))b ls rt:excludes_evm_call depth f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) -> @YDq(strlit "EvmErr")F b.
Proof.
revert F f vs b ls rt;induction depth as[|d IH];intros F f vs b ls rt A L;[discriminate A|].
cbn[excludes_evm_call]in A;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Lookup;[|discriminate A];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
apply(Yzr _(excludes_evm_call d));[intros;eapply IH;eassumption|exact A].
Qed.
Definition Ybu2:=map strlit["heap_mark";"alloc";"buffer_read";"u256_from_be";"heap_release"].
Example reflected_push_helpers:List.forallb(excludes_evm_call 5)Ybu2=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybu3 {F} f(vs:list(panSem.v 64))b ls rt:List.In f Ybu2 ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YDq(strlit "EvmErr")F b.
Proof.
intros In L;apply(Ybu1 5 f vs b ls rt);[exact(proj1(List.forallb_forall _ _)reflected_push_helpers f In)|exact L].
Qed.
End QaFZ.
Module QaFa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QN QaFZ QaAE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ybu4 {F} name sh f es p(s t:state 64 F)err:List.In f Ybu2 ->code s=Yi ->evaluate(DecCall name sh f es p,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ evaluate(p,set_var name val(set_locals(locals s)z))=(Some(Exception(strlit "EvmErr")err),u) /\t=YcU s u name.
Proof.
intros In C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate 1.
- destruct(_&&_)%bool;[|discriminate];destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;exact(conj eq_refl(conj Look(conj B(conj U eq_refl)))).
- intros[= -> -> <-];rewrite C in Look;exfalso;exact(Ybu3 f vs b ls rt In Look(set_locals ls(dec_clock s))z err C B).
Qed.
Lemma Ybu5 {F} f es p(s t:state 64 F)err:List.In f Ybu2 ->code s=Yi ->evaluate(Seq(Call(Some(None,None))f es)p,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists u,evaluate(Call(Some(None,None))f es,s)=(None,u) /\evaluate(p,u)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros In C;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s))as[[r|]u]eqn:R.
- intros[= -> <-];exfalso;refine(@Yzr(strlit "EvmErr")(fun g=>bool_decide(g=f))_ F(Call(Some(None,None))f es)_ s u err C R).
+intros G g vs b ls rt A L;apply bool_decide_spec in A;subst;exact(Ybu3 _ _ _ _ _ In L).
+cbn[avoids_exception];apply bool_decide_spec;reflexivity.
- intros Run;exists u;auto.
Qed.
End QaFa.
Module QO5.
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
Import QT QN QU Qax Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QFz QME Qeb Qad Ql3 Qom QM9 QaFO QaFT QaFa QaAS Qbc.
Lemma Ybu6 {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->evaluate(YRP,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\ w2n hp+32<=w2n Yy/\evaluate(Y5L,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(Ybu4 _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOx).
pose proof(Yaws s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybu4 _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdX entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma Ybu7 {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y5L,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdV s x(w2n dst)(w2n n) /\ evaluate(YSV,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y5L with Seq ?p ?q=>destruct(Ybu5(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVo s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(Ybu4 _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb3 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ybu5(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVq entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Theorem Ybu8 {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YRP,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(Ybu6 s t hp n ret M Hp Cap N Run)as(x&last&Mx&Mem&G&Mk&Tmp&Len&Fit&R&End).
destruct(Ybu7 x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u&z&Mu&Gu&Outside&Push&Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(Ybti s u ev rec tail Globals Keep Ch Place Layout)as(Cu&Eq&Lu).
destruct(YbtR YSV u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push eq_refl)as(Cz&Bound).
destruct(Yte z t _ _ _(eq_trans End Last)Cz)as(Ct&Final);split;[exact Ct|lia].
Qed.
End QO5.
Module QaFb.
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
Import QT QN QU Qj4 QbL QfD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Q2k Qbm QwZ QfD Qbb QaAH QjF QFz QME Qad QFp QO5 QaAG.
Theorem Ybu9 {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YbVE s t ev rec tail.
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YbVh s n N)in Run.
assert(L:=YaTE(YbVg n));rewrite<-(proj1 M)in L.
destruct(YbVC _ _ _ _ _ _ s t(strlit "EvmErr")ret L Run)as[(u&Failed&End)|(v&paid&Pay&Tail)].
{ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(YbNh st u _ ret(proj1 M)Failed)as Same end.
exact(YbVF s t ev rec tail(eq_trans End Same)Ch). }
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(Yte s entry _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbNf entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVf entry paid _ _ _ _(proj1 Ce)(YbVe s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YI6 entry paid ev v(proj1 Ce)Pay)as(G&_).
set(x:=set_locals(locals s)paid)in Tail.
destruct(Yte paid x _ _ _ eq_refl Cp)as(Cx&Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(Ybu8 x t ev rec tail hp n ret(YI _ _ _ _ Pay M)Cx Place(YbVe paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct&Bound).
assert(Bit:Ygv s ev rec<=1)by(unfold Ygv;destruct(_&&_)%bool;lia).
assert(Pos:0<w2n(YbVg n))by(unfold YbVg;destruct(bool_decide _);[change(0<2)|change(0<3)];lia).
split;[exact Ct|lia].
Qed.
End QaFb.
Module Q3a.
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
Import QT QN QU Qj4 QbL Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qxn QbN Qa3 Qa2j QaA7 QaA6 Qbm QwZ Qbb QaAH QFz Qad QFp Q0W QaFb Q23.
Lemma YbuA {F} b(s t:state 64 F)rv:95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(push_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->exists u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(Ybtp s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite Ybtq in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
Theorem YbuB {F} b(s t:state 64 F)ev rec tail hp rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaH s ev rec tail ->YjY ev rec tail ->YUs s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")rv),t) ->YbVE s t ev rec tail.
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(YbuA b s t rv Range(proj1 M)O Run)as(u&Call&End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Yte s entry _ _ _ eq_refl Ch)as(Ce&We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(Ybu9 entry u ev rec tail hp _ rv M Ce Place(YbVe s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu&D).
destruct(YbVF u t _ _ _ End Cu)as(Ct&Wt);change(Ygv entry ev rec)with(Ygv s ev rec)in D;split;[exact Ct|lia].
Qed.
End Q3a.
Module QaFc.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QbK Qab Qxn QbN Qa3 Qf6 Qa2j QaA7 QaA6 Qbm QwZ.
Import QRC Qex FrameIterationWork Qa4 QJ.
Import QFp Q87 Q3a QaFV Qar Qa61 QbJ QL2.
Theorem YbuC {F} (s t:state 64 F)b n:mapped s ->empty_word s ->Yaz5 s ->Ybtb s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygv s ev rec=1) ->YZ s ->95<=w2n b<=127 ->Ye5 s n ->Yayo(dec_clock s)t b ->exists m,Ye5 t m/\m<n.
Proof.
intros M Em Layout Operands Ready Arenas Range Pot(pc&u&z&exn&Run&Handler&End).
destruct(Yayl s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaH s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Yte s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(Ybtt s ev rec tail Arenas(Operands _ _ _ Ch))as(hp&Hp&Cap&Low).
destruct(YbuB(w2n b)en z ev rec tail hp exn Range eq_refl M Ce Layout(YbVe s en _ _ _ eq_refl(Operands _ _ _ Ch))Hp Cap Low Run)as(Cz&Debit).
change(Ygv en ev rec)with(Ygv s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(YtR _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yie caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(Yte z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yaz9 inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(Ygv inner ev rec)with(Ygv z ev rec)in Pay.
destruct(Yte fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(Yg1 t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFc.
Module QxS.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 QwZ.
Import Qex FrameIterationWork Qa4 QJ.
Import SourceSemantics.
Import QaFY.
Definition YQF e:=match e with opcode_returned b _|opcode_failed b _ _=>Ybtz b|_=>false end.
End QxS.
Module QaFd.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QJ QoB QT QmT QaF1.
Open Scope N_scope.
Definition YbuD insertion:=fold_left YRm Yb10(Yb0v|+ (strlit "_mpt_insert_node",insertion) |+ (strlit "_mpt_delete_node_body",YbrB) |+ (strlit "_node_rlp_fill",YbrC)).
Local Opaque Yb0v YbrB YbrC.
Local Transparent Yb0v YbrB YbrC.
End QaFd.
Module QaFe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import QgB QaI QaN Qa6G QgE.
Local Opaque evaluate.
Definition Y43:=If(Cmp asm.Equal(Var Local(strlit "slot"))(Const(n2w 0))) (Assign Local(strlit "result")(Var Local(strlit "r"))) (Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition Y6E:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node"))) (Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))Yb1G).
Example insertion_tail_shape:YUi=Seq Y43 Y6E.
Proof. reflexivity. Qed.
Lemma YbuE {F} (s t:state 64 F)slot r:Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(Y43,s)=(None,t) ->forall a,memory t a=if bool_decide(slot<>n2w 0/\a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;unfold Y43 in E;pose proof(branch_guard s _ slot(n2w 0)S)as G.
destruct(bool_decide(slot=n2w 0))eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(Yri _ _ _ _ G)in E.
rewrite(YMo _ _ _ _ _ R E);intro a;destruct(bool_decide _)eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0)by(intro U;subst;discriminate Test).
rewrite(Ym8 _ _ _ _ G)in E.
destruct(YbQ s t(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_&Hit&Rest);intro a;destruct(bool_decide(slot<>n2w 0/\ a=slot))eqn:A.
+apply bool_decide_spec in A;destruct A as[_ ->];exact Hit.
+apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0/\ a=slot)=true)by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma YbuF {F} (s t:state 64 F):evaluate(Y6E,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Yqr _ _ _ _ E)as(u&A&Tail);destruct(Yqr _ _ _ _ Tail)as(v&B&C).
unfold Yb1G in C;repeat match goal with|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;destruct(eval _ _)in H;[|discriminate H];destruct(is_valid_value _ _ _ _)in H;[injection H as<-|discriminate H]end;reflexivity.
Qed.
Theorem YbuG {F} (s t:state 64 F)slot r:Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(YUi,s)=(None,t) ->forall a,memory t a=if bool_decide(slot<>n2w 0/\ a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(Yqr _ _ _ _ E)as(u&A&B).
rewrite(YbuF _ _ B);exact(YbuE s u slot r S R A).
Qed.
End QaFe.
Module QaFf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import QgB QaN Qa6F.
Import asm.
Import Qa6J.
Local Opaque evaluate.
Definition YbuH addr delta:prog 64:=Seq(Assign Local(strlit "r")(Var Local(strlit "node"))) (Seq(Assign Local(strlit "next_node")(panLang.Load One addr)) (Seq(Assign Local(strlit "next_slot")addr)(Yb1C delta))).
Definition child_address branch:exp 64:=if branch:bool then Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:Yb1T=YbuH(child_address false)(Var Local(strlit "pl")) /\ Yb1U=YbuH(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma YbuI {F} (s:state 64 F)addr v:eval s(panLang.Load One addr)=Some v ->exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w/\v=ValWord w.
Proof.
cbn[eval];destruct(eval s addr)as[[[p]| |]|]eqn:A;destruct(is_wf_shape _ _)eqn:Sh;try discriminate.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p)as[w]eqn:M;intros[= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F)key e:evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros[= <-];eauto|discriminate].
Qed.
Lemma YbuJ {F} (s:state 64 F)branch v:eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn[child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition YbuK {F} (s:state 64 F):=exists slot child,Ya s(strlit "next_slot")slot/\Ya s(strlit "next_node")child/\memory s slot=panSem.Word child.
Theorem YbuL {F} branch delta(s t:state 64 F)node:Ya s(strlit "node")node ->evaluate(YbuH(child_address branch)delta,s)=(None,t) ->memory t=memory s/\Ya t(strlit "r")node/\YbuK t.
Proof.
intros Node E;destruct(Yqr _ _ _ _ E)as(u&Save&Body).
destruct(Yqr _ _ _ _ Body)as(v&Fetch&Tail).
destruct(Yqr _ _ _ _ Tail)as(z&Slot&Advance).
destruct(Yqr _ _ _ _ Advance)as(y&Level&Go).
destruct(assigned_value _ _ _ _ Go)as(gv&_& ->);destruct(assigned_value _ _ _ _ Level)as(lv&_& ->).
destruct(assigned_value _ _ _ _ Slot)as(sv&Address& ->).
destruct(assigned_value _ _ _ _ Fetch)as(cv&Read& ->).
destruct(YbuI _ _ _ Read)as(p&w&At&M& ->).
rewrite YbuJ,At in Address;injection Address as<-.
rewrite(YMo _ _ _ _ _ Node Save)in*.
split;[reflexivity|];split.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold Ya;cbn[set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaFf.
Module QaFg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import QgB QaN.
Import asm.
Import QaFe.
Local Opaque evaluate.
Import QaFf.
Definition cursor_link {F} (s:state 64 F):=exists slot node,Ya s(strlit "slot")slot/\ Ya s(strlit "node")node/\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma YbuM {F} (s t:state 64 F)slot child:Ya s(strlit "next_slot")slot ->Ya s(strlit "next_node")child ->evaluate(Y6E,s)=(None,t) ->Ya t(strlit "slot")slot/\Ya t(strlit "node")child.
Proof.
intros S N E;destruct(Yqr _ _ _ _ E)as(u&A&Tail).
destruct(Yqr _ _ _ _ Tail)as(v&B&C).
destruct(assigned_value _ _ _ _ C)as(lv&_& ->).
rewrite(YMo _ _ _ _ _ N A)in*.
assert(Su:Ya(set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(YMo _ _ _ _ _ Su B).
unfold Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QaFg.
Module QaFh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Import QaO.
Import asm.
Import Qa6J.
Local Opaque evaluate.
Import QaFf Qsd QaB QnL.
Definition YbuN {F} (s t:state 64 F)node:=inactive(strlit "go")t \/ (memory t=memory s/\Ya t(strlit "r")node/\YbuK t).
Definition YbuO {F} p:=forall(s t:state 64 F)node,code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->YbuN s t node.
Definition YbuP k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma YbuQ {F} p:framed(strlit "go")p=true ->@YbuO F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,Ya in*;rewrite(Ybf _ _ Q s t None E I);exact Off.
Qed.
Lemma YbuR {F} g a b:@YbuO F a ->@YbuO F b ->@YbuO F(If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma YbuS {F} k v(s z u:state 64 F)node:YbuP k ->memory z=memory s ->YbuN(set_var k v(set_locals(locals s)z))u node ->YbuN s(YcU s u k)node.
Proof.
intros(_&G&R&P&W)M[Off|(Heap&Saved&p&w&Ps&Ws&Cell)].
- left;eapply Ycy;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(Ycy _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(Ycy _ _ _ _ _ P Ps)|split;[exact(Ycy _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma YbuT {F} k v p(s z u:state 64 F)node:YbuP k ->@YbuO F p ->code z=Yi ->memory z=memory s ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->YbuN s(YcU s u k)node.
Proof.
intros T P C M N Off E;apply(YbuS k v s z u node T M);apply(P(set_var k v(set_locals(locals s)z))u node C);[| |exact E];destruct T as(D&G&_);unfold inactive,Ya in*;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YbuU {F} k sh e p:YbuP k ->@YbuO F p ->@YbuO F(Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(YdW _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(YbuT k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma YbuV {F} k sh f args p:YbuP k ->YaEx f=true ->@YbuO F p -> @YbuO F(DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&L&Run&Body& ->).
rewrite C in L;pose proof(YPI _ Read vs pc ls rt L(set_locals ls(dec_clock s))z _ C Run)as M.
apply(YbuT k v p s z u node T B(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) (f_equal fst M)N Off Body).
Qed.
Theorem YbuW {F}:@YbuO F Yb1R/\@YbuO F Yb1S.
Proof.
split.
all:repeat first[solve[apply YbuQ;reflexivity]|apply YbuR|apply YbuU;[repeat split;discriminate|]|apply YbuV;[repeat split;discriminate|vm_compute;reflexivity|]|solve[intros s t node C N Off E;right;exact(YbuL false(Var Local(strlit "pl"))s t node N E)]|solve[intros s t node C N Off E;right;exact(YbuL true(panLang.Const(n2w 1))s t node N E)]].
Qed.
End QaFh.
Module QaFi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QN.
Open Scope N_scope.
Import Ast.
Import QT QaA Qa3D.
Import list.
Import Qam.
Local Opaque evaluate Yi.
Import QaR Qa6 QaI QGo.
Definition YbuX(node a:word 64):Prop:=a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/a=(node+n2w 24)%w.
Lemma YbuY {F} (s t:state 64 F)node i:Ya s(strlit "nd")node ->evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->forall a,memory t a=if bool_decide(a=(node+n2w i)%w)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd E;destruct(YbQ s t _(panLang.Const(n2w 0))_(n2w 0) (Ybg _ _ _ _ Nd)eq_refl E)as(_&Hit&Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w))eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem YbuZ {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YYu,s)=(None,t) ->forall a,memory t a=if bool_decide(YbuX node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbM _ _ _ _ _ E I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcV _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(YcV _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(z&C&End).
destruct(YbiX entry x node 8 Nd A)as(Nx&M1).
destruct(YbiX x y node 16 Nx B)as(Ny&M2).
destruct(YbiX y z node 24 Ny C)as(_&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
intro a;change(memory z a=if bool_decide(YbuX node a)then panSem.Word(n2w 0)else memory s a);rewrite(YbuY y z node 24 Ny C a),(YbuY x y node 16 Nx B a),(YbuY entry x node 8 Nd A a).
unfold YbuX;repeat match goal with|-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P)eqn:? end;try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;tauto.
Qed.
End QaFi.
Module QaFj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Import QgB Qa6F QaO QgE.
Import asm.
Local Opaque evaluate.
Import QaFf QaB QnL QaFh QaFi QGo Q1e.
Definition Ybua {F} (s t:state 64 F)node:=inactive(strlit "go")t \/ ((forall a,memory t a=if bool_decide(YbuX node a)then panSem.Word(n2w 0)else memory s a) /\ Ya t(strlit "r")node/\YbuK t).
Theorem Ybub {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(Yrb,s)=(None,t) ->Ybua s t node.
Proof.
intros Code N Off E;let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yri _ _ _ _ Guard)in E;left;unfold inactive,Ya in*;lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(Ybf(strlit "go")cmd eq_refl s t None E I)end;exact Off.
- rewrite(Ym8 _ _ _ _ Guard)in E;destruct(YdW _ _ _ _ _ _ E)as(val&fin&_&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqr _ _ _ _ Run)as(u&Check&Tail).
pose proof(YID _ _ entry u Code Check)as ->;destruct(Yqr _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YbiY entry z node Code En Inval)as[Loc _].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:YbuN z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@YbuO F cmd)end.
{ apply YbuR;[apply YbuQ;reflexivity|apply YbuR;[exact(proj1 YbuW)|exact(proj2 YbuW)]]. }
exact(B z fin node(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code)Nz Offz Choose). }
destruct Arm as[Stop|(Mem&R&p&w&P&W&Cell)].
+left;eapply Ycy;[discriminate|exact Stop].
+right;split.
*intro a;change(memory fin a=if bool_decide(YbuX node a)then panSem.Word(n2w 0)else memory s a);rewrite Mem;exact(YbuZ entry z node Code En Inval a).
*split;[eapply Ycy;[discriminate|exact R]|exists p,w;split;[eapply Ycy;[discriminate|exact P]|split;[eapply Ycy;[discriminate|exact W]|exact Cell]]].
Qed.
End QaFj.
Module QaFk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import QgB Qa6G QaO.
Import asm.
Import QaFe.
Local Opaque evaluate.
Import QaFf QaFg QaFi.
Definition Ybuc {F} (s:state 64 F):=cursor_link s \/Ya s(strlit "node")(n2w 0).
Definition Ybud(slot node a:word 64):=YbuX node a/\ ~(slot<>n2w 0/\ a=slot).
Lemma Ybue {F} (s v t:state 64 F)node slot: (slot<>n2w 0 ->memory s slot=panSem.Word node) -> (forall a,memory v a=if bool_decide(YbuX node a)then panSem.Word(n2w 0)else memory s a) ->Ya v(strlit "slot")slot ->Ya v(strlit "r")node ->YbuK v ->evaluate(YUi,v)=(None,t) ->Ybuc t/\ forall a,memory t a=if bool_decide(Ybud slot node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Link Cached S R(p&child&Ps&Cs&Read)Tail.
pose proof(YbuG v t slot node S R Tail)as Write.
assert(Final:forall a,memory t a=if bool_decide(Ybud slot node a)then panSem.Word(n2w 0)else memory s a).
{ intro a;rewrite Write,Cached;unfold Ybud.
destruct(bool_decide(slot<>n2w 0/\a=slot))eqn:Hit;destruct(bool_decide(YbuX node a))eqn:Cache;destruct(bool_decide(YbuX node a/\ ~(slot<>n2w 0/\ a=slot)))eqn:Both;try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;try tauto;destruct Hit as[N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(Yqr _ _ _ _ Tail)as(u&Parent&Rotate).
assert(U:Ya u(strlit "next_slot")p/\Ya u(strlit "next_node")child).
{ unfold Ya;rewrite(Ybf(strlit "next_slot")Y43 eq_refl v u None Parent I),(Ybf(strlit "next_node")Y43 eq_refl v u None Parent I);auto. }
destruct(YbuM u t p child(proj1 U)(proj2 U)Rotate)as[P C].
destruct(decide(child=n2w 0))as[->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p)in Read;destruct(bool_decide(YbuX node p))eqn:Cl;[injection Read as<-;contradiction|].
rewrite Final;destruct(bool_decide(Ybud slot node p))eqn:H;[|exact Read].
apply bool_decide_spec in H as[H _];apply(proj2(bool_decide_spec _))in H;congruence.
Qed.
End QaFk.
Module QaFl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QmT QU QJ.
Open Scope N_scope.
Import QgB Qa6G Qa6F QaO QgE.
Import asm.
Local Opaque evaluate.
Import QaFf QaB QnL Q1e QaFj QaFk.
Definition Ybug {F} (s t:state 64 F):=inactive(strlit "go")t \/ (Ybuc t/\exists node slot,Ya s(strlit "node")node/\Ya s(strlit "slot")slot/\ forall a,memory t a=if bool_decide(Ybud slot node a)then panSem.Word(n2w 0)else memory s a).
Definition Ybuh {F} p:=forall(s t:state 64 F),code s=Yi ->Ybuc s ->evaluate(p,s)=(None,t) ->Ybug s t.
Definition Ybui k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma Ybuj {F} k val(s:state 64 F):Ybui k ->Ybuc s ->Ybuc(set_var k val s).
Proof.
intros(Dn&Ds&Dg) [(slot&node&S&N&Old)|Z];[left;exists slot,node|right];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma Ybuk {F} k(s t:state 64 F):Ybui k ->Ybuc t ->Ybuc(YcU s t k).
Proof.
intros(Dn&Ds&_) [(slot&node&S&N&Old)|Z];[left;exists slot,node;split;[eapply Ycy;eassumption|split;[eapply Ycy;eassumption|exact Old]]|right;eapply Ycy;eassumption].
Qed.
Lemma Ybul {F} k sh e p:Ybui k ->@Ybuh F p ->@Ybuh F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(YdW _ _ _ _ _ _ E)as(v&z&_&Body& ->).
destruct(B(set_var k v s)z C(Ybuj k v s Temp Cur)Body)as[Off|(Link&node&slot&N&S&Data)].
- left;eapply Ycy;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(Ybuk k s z Temp Link)|exists node,slot].
destruct Temp as(Dn&Ds&_);unfold Ya in*;cbn[set_var set_locals locals]in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _)in*;intuition congruence.
Qed.
Lemma Ybum {F} (s t:state 64 F):Ya s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->evaluate(Yrb,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
rewrite(Yri _ _ _ s(branch_guard s _ _(n2w 0)N))in E.
unfold inactive,Ya in*;lazymatch type of E with evaluate(?p,s)=_=>rewrite(Ybf(strlit "go")p eq_refl s t None E I)end;exact Off.
Qed.
Theorem Ybun {F}:@Ybuh F Ydz.
Proof.
repeat(apply Ybul;[repeat split;discriminate|]).
intros s t C Cur E;destruct(Yqr _ _ _ _ E)as(u&Reset&Rest).
destruct(Yqr _ _ _ _ Rest)as(v&Choice&Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->Ybug s t).
{ intro V;left;unfold inactive,Ya;rewrite(Ybf(strlit "go")YUi eq_refl v t None Tail I);exact V. }
destruct Cur as[(slot&node&S&N&Old)|Z].
- assert(Nu:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybub entry v node C Nu Off Choice)as[Done|(Mem&R&Child)];[apply Stop,Done|].
assert(Sv:Ya v(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yrb eq_refl entry v None Choice I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(Ybue s v t node slot Old Mem Sv R Child Tail)as[Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(Ybum entry v);[unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End QaFl.
Module QaFm.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QaP.
Open Scope N_scope.
Definition Ybuo(m n:Yxn):=forall a,n a=m a \/n a=Word(n2w 0).
Definition occupied(m:Yxn)(a:word 64):N:=if bool_decide(m a=Word(n2w 0))then 0 else 1.
Lemma Ybup:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma Ybuq m n a:Ybuo m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a)as[->|Z];[reflexivity|rewrite Z,Ybup;apply N.le_0_l].
Qed.
Lemma Ybur m n a:Ybuo m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a)as[Eq|Z];[contradiction|].
unfold occupied;rewrite Z,Ybup;destruct(bool_decide(m a=Word(n2w 0)))eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix(size:nat)(m:Yxn):N:=match size with|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k))end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn[occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma Ybus k m n:Ybuo m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn[occupied_prefix];apply N.add_le_mono;[exact IHk|apply Ybuq,H].
Qed.
Lemma Ybut k m n:Ybuo m n ->forall i,(i<k)%nat ->n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as[|k IH];intros i Bound Diff;[lia|];cbn[occupied_prefix].
destruct(Nat.eq_dec i k)as[->|Ne].
- pose proof(Ybus k m n H);pose proof(Ybur m n _ H Diff);lia.
- specialize(IH i ltac:(lia)Diff);pose proof(Ybuq m n(n2w(N.of_nat k))H);lia.
Qed.
Definition Ybuu:=occupied_prefix(N.to_nat(dimword 64)).
Lemma Ybuv a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End QaFm.
Module QaFn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QmT QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QnL Q1e QaFk QaFl QaFm.
Local Opaque Ybuu.
Definition Ybuw {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem Ybux {F} (s t:state 64 F):code s=Yi ->Ybuc s ->evaluate(Ydz,dec_clock s)=(None,t) -> ~inactive(strlit "go")t ->Ybuc t/\Ybuo(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(Ybun(dec_clock s)t Code Link E)as[Stop|(Next&node&slot&_&_&Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(Ybud slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:= |here_insert_prefix:continuing_insert_prefix s s 0|extend_insert_prefix u t k:continuing_insert_prefix s u k ->evaluate(Ydz,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->continuing_insert_prefix s t(k+if bool_decide(Ybuw u t)then 1 else 0).
End QaFn.
Module QaFo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QmT QcW QU QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Qs0.
Definition Ybuy:=map strlit["node";"slot";"level";"result";"go"].
Definition Ybuz {F} names(s:state 64 F):=forall key,List.In key names ->exists w,Ya s key w.
Fixpoint encode_slots {F} names(s:state 64 F):N:=match names with|[]=>0|key::tail=>Yva w2n s key+dimword 64*encode_slots tail s end.
Definition Ybv0(names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma Ybv1 {F} names(s:state 64 F):encode_slots names s<Ybv0 names.
Proof.
unfold Ybv0;induction names as[|a xs IH];[reflexivity|];cbn[List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:Yva w2n s a<dimword 64).
{ unfold Yva;destruct(FLOOKUP(locals s)a)as[[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma Ybv2 {F} names(s t:state 64 F):Ybuz names s ->Ybuz names t ->encode_slots names s=encode_slots names t ->forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as[|a xs IH];intros S T E k M;[inversion M|].
destruct(S a(or_introl eq_refl))as(v&V);destruct(T a(or_introl eq_refl))as(w&W).
cbn[encode_slots]in E;rewrite(Yxd _ _ _ _ V),(Yxd _ _ _ _ W)in E.
assert(C:encode_slots xs s=encode_slots xs t/\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct C as[Tail Word];destruct M as[<-|Inside].
- unfold Ya in V,W;rewrite V,W;apply(f_equal(@n2w 64))in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma Ybv3 {F} names(s t:state 64 F):Ybuz names s ->evaluate(Ydz,s)=(None,t) ->Ybuz names t.
Proof.
intros B E k H;destruct(B k H)as(w&W).
pose proof(YbFw k Ydz eq_refl s t None E I)as Sh.
unfold YKo in Sh;unfold Ya in*;rewrite W in Sh.
destruct(FLOOKUP(locals t)k)as[[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End QaFo.
Module QaFp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QmT QJ.
Open Scope N_scope.
Import QgB QaO.
Import asm.
Local Opaque evaluate.
Import QaFo QaB QXv.
Definition writable(names:list mlstring)k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names(p:prog 64):bool:=match p with|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b|Seq a b|If _ a b=>writes_locals names a&&writes_locals names b|Assign Local k _|panLang.Call(Some(Some(Local,k),None))_ _=>writable names k|panLang.Call(Some(None,None))_ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Definition Ybv4 {F} names(s t:state 64 F):=forall k,~List.In k names ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma Ybv5 {F} names key(s z u:state 64 F)v:Ybv4(key::names)(set_var key v(set_locals(locals s)z))u ->Ybv4 names s(YcU s u key).
Proof.
intros H k D;destruct(decide(k=key))as[->|Dif].
- unfold YcU;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(Yb17 s u key k ltac:(congruence)),H by(cbn;intuition congruence).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ybv6 names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as(v&Inside&Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem Ybv7 {F} p:forall names,writes_locals names p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->Ybv4 names s t.
Proof.
induction p;intros names Q st fin E;cbn[writes_locals]in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(Ybf k cmd eq_refl initial last None E I)end].
- destruct(YdW _ _ _ _ _ _ E)as(v&u&_&Run& ->).
eapply(Ybv5 names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(Ybf k(Assign Local m e)_ st fin None E I).
cbn[framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(Ybv6 names k m Q D Eq).
- destruct(Yqr _ _ _ _ E)as(u&A&B);apply andb_true_iff in Q as[Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(Ybf k cmd _ a b None E I)end;cbn[framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(Ybv6 names k key Q D Eq).
- destruct(Yhp _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&_&_&_&Run& ->).
exact(Ybv5 names m st z u val(IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals Ybuy Ydz=true.
Proof. reflexivity. Qed.
Lemma Ybv8 {F} (s t:state 64 F):evaluate(Ydz,s)=(None,t) ->Ybv4 Ybuy s t.
Proof. apply(Ybv7 Ydz Ybuy row_writes_checked). Qed.
End QaFp.
Module QaFq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import QgB QaA.
Import asm.
Local Opaque evaluate.
Import QGo Q1e Qam Qab Qaj QcZ.
Definition Ybv9 {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition YbvA {F} (s:state 64 F):=Ybv9(Qab.Yj s).
Definition YbvB {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->YbvA t=YbvA s.
Local Opaque Yi.
Definition YbvC f:=bool_decide(f=strlit "min").
Lemma YbvD {F} allow f ps p sh: @Ya8g F _(@Ybv9 F)allow ->FLOOKUP Yi f=Some(ps,(p,sh)) ->Qaj.Ymw allow p=true ->@Ya8f F _(@Ybv9 F)f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with(if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as<- _ _;exact(YCb(@Ybv9 F)allow Env p Q).
Qed.
Lemma YbvE {F}:@Ya8g F _(@Ybv9 F)YbvC.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(YbvD no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_min)One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma YbvF {F}:@Ya8f F _(@Ybv9 F)(strlit "common_prefix_length").
Proof.
refine(YbvD YbvC _[(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (Yh guestFn_common_prefix_length)One YbvE _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma YbvG {F} p:Qaj.Ymw no_reads p=true ->@YbvB F p.
Proof. intros Q s t Code E;exact(YCb(@Ybv9 F)no_reads(fun _ X=>False_rect _(Bool.diff_false_true X))_ Q s t None Code E). Qed.
Lemma YbvH {F} a b:@YbvB F(panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[p]| |]|],(eval s b)as[v|];try discriminate E.
destruct(mem_stores _ _ _ _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Lemma YbvI {F} p q:@YbvB F p ->@YbvB F q ->@YbvB F(Seq p q).
Proof.
intros P Q s t C E;destruct(Yqr _ _ _ _ E)as(u&A&B).
exact(eq_trans(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)B)(P s u C A)).
Qed.
Lemma YbvJ {F} g p q:@YbvB F p ->@YbvB F q ->@YbvB F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma YbvK {F}:@YbvB F YYu.
Proof.
intros s t Code E;destruct(YbM _ _ _ _ _ E I)as(vs&b&ls&rt&val&u&_&Look&Run&_& ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as<- _ _;destruct(YcV _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(YcV _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(z&C&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(YbvA z=YbvA s).
rewrite(YbvH _ _ y z(eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code))C).
rewrite(YbvH _ _ x y(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)B).
exact(YbvH _ _(set_locals ls(dec_clock s))x Code A).
Qed.
End QaFq.
Module QaFr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QmT QU QJ.
Open Scope N_scope.
Import QgB Qa6G Qa6F QaO.
Import asm.
Import QaFe.
Local Opaque evaluate.
Import QaFf QaB QnL Q1e Qab QaFq.
Local Opaque Yi evaluate.
Definition YbvL {F} p:=forall(s t:state 64 F),code s=Yi ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/YbvA t=YbvA s.
Lemma YbvM {F} p:@YbvB F p ->@YbvL F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma YbvN {F} p:framed(strlit "go")p=true ->@YbvL F p.
Proof. intros Q s t C Off E;left;unfold inactive,Ya in*;rewrite(Ybf _ _ Q s t None E I);exact Off. Qed.
Lemma YbvO {F} g p q:@YbvL F p ->@YbvL F q ->@YbvL F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma YbvP {F} p q:framed(strlit "go")p=true ->@YbvB F p ->@YbvL F q ->@YbvL F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(Yqr _ _ _ _ E)as(u&A&B).
assert(U:inactive(strlit "go")u)by(unfold inactive,Ya;rewrite(Ybf _ _ G s u None A I);exact Off).
destruct(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)U B)as[Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma YbvQ {F} k sh e p:k<>strlit "go" ->@YbvL F p ->@YbvL F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(YdW _ _ _ _ _ _ E)as(v&u&_&Run& ->).
assert(U:inactive(strlit "go")(set_var k v s))by(unfold inactive,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P(set_var k v s)u C U Run)as[Stop|Same];[left;eapply Ycy;eassumption|right;exact Same].
Qed.
Lemma YbvR {F} k sh f args p:k<>strlit "go" ->@Ya8f F _(@Ybv9 F)f -> @YbvL F p ->@YbvL F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&Look&Run&Body& ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Same.
set(entry:=set_var k v(set_locals(locals s)z))in*.
assert(U:inactive(strlit "go")entry)by(unfold inactive,Ya,entry in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)U Body)as[Z|Pass].
- left;eapply Ycy;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma YbvS {F} g args:@YbvB F(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip).
Proof. intros s t C E;rewrite(YID g args s t C E);reflexivity. Qed.
Theorem YbvT {F}:@YbvL F Yrb.
Proof.
repeat first[solve[apply YbvN;reflexivity]|solve[apply YbvM,YbvG;reflexivity]|apply YbvO|apply YbvQ;[discriminate|]|apply YbvR;[discriminate|exact YbvF|]|apply YbvP;[reflexivity|first[apply YbvS|apply YbvK]|]].
Qed.
Lemma YbvU {F}:@YbvB F YUi.
Proof. rewrite insertion_tail_shape;apply YbvI;[apply YbvJ;[apply YbvG;reflexivity|apply YbvH]|apply YbvG;reflexivity]. Qed.
Definition YbvV {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/YbvA t=YbvA s.
Lemma YbvW {F} k sh e p:k<>strlit "go" ->@YbvV F p ->@YbvV F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(YdW _ _ _ _ _ _ E)as(v&u&_&Body& ->).
destruct(P(set_var k v s)u C Body)as[Off|Same];[left;eapply Ycy;eassumption|right;exact Same].
Qed.
Theorem YbvX {F}:@YbvV F Ydz.
Proof.
repeat(apply YbvW;[discriminate|]);intros s t C E;destruct(Yqr _ _ _ _ E)as(u&Reset&Rest).
destruct(Yqr _ _ _ _ Rest)as(v&Choose&Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbvT entry v C Off Choose)as[V|Same].
- left;unfold inactive,Ya;rewrite(Ybf(strlit "go")YUi eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(YbvU v t(eq_trans(evaluate_code_invariant _ _ _ _ Choose)C)Tail)Same).
Qed.
End QaFr.
Module QaFs.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaR.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YbvY {F} p(s u t:state 64 F)r:clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t(clock s-clock u)(conj Next Done))as Extra.
replace(clock u+(clock s-clock u))with(clock s)in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal(@clock 64 F)Eq)as C;cbn[clock set_clock]in C;lia.
Qed.
Theorem YbvZ {F} g b(s u t:state 64 F)body_result r:Yan g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->Ykp body_result=true ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold Yan in Guard.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as[Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body)as Smaller;cbn[clock dec_clock set_clock]in Smaller.
apply(YbvY(While g b)s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b))in Run;cbn[evaluate_body]in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as[result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End QaFs.
Module QaFt.
Import Base Classical.
Import panLang.
Import panSem.
Import Qaz QaFs.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop) (phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=terminal \/exists u h,valid u/\clock u<clock s/\phase u<=phase s/\ (phase u=phase s ->environment u=environment s) /\ evaluate(p,u)=(r,t) /\source_work charge p u=Some h/\ k<=edge+h.
Definition Ybva(s:state 64 F):=phase s*size+index s.
Lemma Ybvb s u:valid s ->valid u ->Ybva s=Ybva u ->phase s=phase u/\index s=index u.
Proof.
intros S U;unfold Ybva;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy(phase s)(phase u))as[L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first[assert((phase s+1)*size<=phase u*size)by(apply N.mul_le_mono_r;lia)|assert((phase u+1)*size<=phase s*size)by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem Ybvc s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->exists path:list N,NoDup path/\(forall id,In id path ->exists u,valid u/\id=Ybva u/\ clock u<=f/\phase u<=phase st/\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\ j<=terminal+edge*N.of_nat(length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros st j<- V E W;destruct(advance st r t j V E Done W)as[Stop|(u&h&Vu&Lt&Le&Env&EU&WU&Paid)].
- exists[];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH(clock u)Lt u h eq_refl Vu EU WU)as(xs&ND&Seen&Cost).
exists(Ybva st::xs);split.
+constructor;[|exact ND];intro In0;destruct(Seen _ In0)as(z&Vz&Id&Cl&Ph&Same&EZ).
destruct(Ybvb st z V Vz Id)as[P K].
apply(YbvY p st z t r ltac:(lia)E EZ Done).
apply(restore st z V Vz K);rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
+split.
*intros x[<-|Member];[exists st;repeat split;auto;lia|].
destruct(Seen x Member)as(z&Vz&Id&Cl&Ph&Same&EZ).
exists z;split;[exact Vz|split;[exact Id|split;[lia|split;[lia|split;[|exact EZ]]]]].
intro Eq;rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
*cbn[length];rewrite Nat2N.inj_succ;nia. }
destruct(Trace(clock s)s k eq_refl S Run Work)as(xs&ND&Seen&Cost).
set(cap:=(1+phase s)*size).
assert(Incl:incl xs(List.map N.of_nat(seq 0(N.to_nat cap)))).
{ intros x I;destruct(Seen x I)as(u&V& -> &_&Le&_).
apply in_map_iff;exists(N.to_nat(Ybva u));split;[apply N2Nat.id|apply in_seq].
assert(Ybva u<cap)by(unfold Ybva,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl)as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End QaFt.
Module QaFu.
Import Base.
Import panLang.
Import panSem.
Import Qa07 Qaz.
Import List.
Import ListNotations.
Open Scope N_scope.
Import words.
Import panProps.
Import QaR Qbt QQ QbZ QaFt.
Theorem Ybvd {F X} charge g b(valid:state 64 F->Prop) (phase index:state 64 F->N)(env:state 64 F->X)size price: @Yb7 F charge b price ->(forall s,valid s ->mapped s) -> (forall s,valid s ->index s<size) -> (forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) -> (forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->Ykp r=true -> (valid u/\phase u<=phase s/\(phase u=phase s ->env u=env s)) \/Yan g u=false) ->forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->source_work charge(While g b)s=Some k ->k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(Ybvc(While g b)charge valid phase index env size(guard+(guard+price)) (guard+price)Index Restore); [|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite YaR in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;unfold guard;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[left;injection W as<-;unfold guard;lia|].
destruct(clock s=?0)eqn:Z;[left;injection W as<-;unfold guard;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaB charge b(dec_clock s))as[j J].
pose proof(cost(dec_clock s)_ _ _(Map s small)B nt J)as cap.
rewrite<-YaR,J in W.
destruct(Ykp res)eqn:R.
2:{ left;injection W as<-;unfold guard;lia. }
assert(tail:evaluate(While g b,u)=(out,st))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaB charge(While g b)u)as[a A];rewrite A in W;injection W as<-.
destruct(Step s res u small ltac:(lia)B R)as[(U&Le&Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B)as Less.
cbn[clock dec_clock set_clock]in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite YaR in A;cbn[work_layer]in A;rewrite stop in A;injection A as<-;left;unfold guard;lia. }
unfold guard in*;nia.
Qed.
End QaFu.
Module QaFv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QmT QQ QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Q1e QaFk QaFn QaFm QaFp QaFo QaFq Qab QkH Qdd QmP QaR.
Import FunctionalExtensionality.
Definition Ybve {F} (entry s:state 64 F):=mapped s/\Ybuc s/\ Ybuz Ybuy s/\Ybv4 Ybuy entry s.
Definition Ybvf {F} (s:state 64 F):=(memory s,YbvA s).
Lemma Ybvg {F} (entry s u:state 64 F):Ybve entry s ->Ybve entry u ->encode_slots Ybuy s=encode_slots Ybuy u ->Ybvf s=Ybvf u ->set_clock(clock s)u=s.
Proof.
intros(_&_&Ws&Fs) (_&_&Wu&Fu)Bank[=Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key Ybuy))as[In0|Out].
- symmetry;exact(Ybv2 Ybuy s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in*;subst;reflexivity.
Qed.
Definition Ybvh:=1+(1+dimword 64)*Ybv0 Ybuy.
Definition Ybvi:=4+(4+Yne Ydz YaDy)*Ybvh.
Lemma Ybvj {F} (s t:state 64 F):evaluate(Ydz,s)<>(Some panSem.Continue,t).
Proof. exact(QkH.YE5 Ydz eq_refl s t). Qed.
Local Opaque Ybuu Ybv0 encode_slots Ydz Yne.
End QaFv.
Module QaFw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qb4 QJ Qap.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Q1e QaFn Qab QaR.
Import FunctionalExtensionality.
Import QaFv Qa6R.
Definition Ybvk:=declaration_work Yb2A(1+Ybvi+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque Ybvi.
End QaFw.
Module QaFx.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qgb QbQ QaFd QaFw.
Definition Ybvl:=Eval vm_compute in match YaN(YbuD Ybvk)(strlit "mpt_set")with Some n=>n|None=>0 end.
End QaFx.
Module QaFy.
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
Import QT QU QN Qax QAZ Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT Qa6 Qbe Qao Qbb Qgn Qes QoE QqH QdN QdL QaB4 QaDk Q6S QoR.
Theorem Ybvm {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1R in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:Yacf entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZ0 entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacJ entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacH in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
intros cell Below.
pose proof(YZ8 pre tab heap ns ord pos size stride(2*cap)next Lz ltac:(lia))as Lp.
transitivity(memory pre cell).
- exact(Ybcp pre fin tab next size stride heap ns ord pos(2*cap)value ret Cp Tp(YaT _ _ _)Vp Lp Tail cell(or_introl Below)).
- exact(Ybk8 entry z tab heap cap stride next _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell Below).
Qed.
End QaFy.
Module QaFz.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe Qao Qbb Qgn Qzu QdL.
Import Q6M.
Import alignment.
Import Parameters.
Import QFb QaCa QaFy QaB5.
Theorem Ybvn {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbZ1 entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call)as(ns&ord&stop& -> &_&_&_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(Ybcw pre fin tab heap ns ord(pos+n2w 1)%w size stride(2*cap)(next+n2w 1)%w next n p d ret(conj Layout Next)BI ltac:(lia)ltac:(lia)ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(or_introl Apart)).
- exact(Ybvm entry z tab heap next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call cell Apart).
Qed.
End QaFz.
Module QaG0.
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
Import QT QU QN Qax Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QoE QqH QaL QdN QdL QaB4 QaDk QoR QDv QaCE QSW.
Theorem Ybvo {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\(exists ns ord,YmX tab ns ord(2*cap) /\Yao t tab 40 ns) /\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5R,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yi9 cap stride/\ YjM cap stride).
{ unfold Yi9,YjM;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:Yacf entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZ0 entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacJ entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacH in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(Ybc0 pre fin tab ns idx bit ret Tp(YaT _ _ _)Bp Ns Tail)as(Id&Domains&Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|split].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+pose proof(YbWW pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaT _ _ _)Bp Tail)as(_&_&Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell Below;transitivity(memory pre cell).
+change(memory fin cell=memory pre cell);rewrite Writes,YVD;[reflexivity|].
exact(proj1(Ybcn tab ns ord(2*cap)idx idx cell Range ltac:(lia)ltac:(lia) (or_introl Below))).
+exact(Ybk8 entry z tab heap cap stride idx _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell Below).
Qed.
End QaG0.
Module QaG1.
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
Import QT QU QN Qax QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qbe Qao Qbb Qgn Qzu QdL.
Import Q6M QFb QaCZ QaG0 QaCa QBN Qaa.
Theorem Ybvp {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yu0)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybvo entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns&ord&Range&Ns) &Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye3 40)=Some(ValWord ns))by(exact(Ydt pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(Ybcv pre fin tab ns ord(2*cap)ni nl n p ret cell Range(or_introl Apart)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaT _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- exact(Frame cell Apart).
Qed.
Theorem Ybvq {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y73 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(Ybvp pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell Apart).
- exact(Ybcq entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call cell(or_introl Apart)).
Qed.
End QaG1.
Module QaG2.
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
Import QT QU QN QQ QgJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT QsX Qa6 Qao Qbb Qgn Qes Qzu QdL.
Import Q6M Qlj QdN.
Import alignment.
Import Parameters.
Import QaBe Q8y Qna QaBb QAh Qab QaBi Qm0 QFb QaCb QaFz QaG1.
Theorem Ybvr {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YDZ s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YAZ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLZ s nodes live tag stored bits ->YRb s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE2 YjI,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(Yj t)cell=memory(Yj s)cell);rewrite<-Final,<-Fr.
assert(Hpu:Yn u heap)by(change(Yn(Yj u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
destruct(N.lt_trichotomy(w2n next)cap)as[Free|[Edge|Full]].
- exact(Ybcx u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia) (Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail cell(or_introl Apart)).
- exact(Ybvq u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min Edge(Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail cell Apart).
- exact(Ybvn u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min(conj Full Room)BN BP Mu Tu Du Vu I P Tail cell Apart).
Qed.
End QaG2.
Module Q3j.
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
Import QT QU QN Qax QQ Qil QgJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdL.
Import Q6M QdN.
Import alignment.
Import Parameters.
Import Q8y QaBb QPQ Qm0 QaC5 QOe QQx Qab QaCA QaCB QU9 Qsz QxY QeM Q7U QgQ QaCa QaG2.
Theorem Ybvs {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YAZ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->size=20 \/size=52 ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbp s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell Apart;change(memory(Yj t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(Ybcu pre fin tab nodes order cap leaf value ret cell Range(or_introl Apart)ltac:(pose proof(Before leaf Live);lia)).
+apply(Ydt pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[->| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
intros cell Apart;change(memory(Yj t)cell=memory s cell);rewrite Frame.
exact(Ybvr pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New cell Apart).
Qed.
Theorem Ybvt {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret:YwF s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YAZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Low Lim Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell Apart;change(memory last cell=memory(Yj s)cell);rewrite<-F0.
apply(Ybvs st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Above.
- exact SR.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Apart.
Qed.
End Q3j.
Module Q88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC Qdb Qtw Qvo Qy5 QCa QaA QJ QU.
Open Scope N_scope.
Definition Ybvu:=indexed_address(strlit "al_addrs")YvL 8.
Example address_key_syntax:access_key=panLang.Load One Ybvu.
Proof. reflexivity. Qed.
Lemma Ybvv {F} (s t:state 64 F):evaluate(Y61 access_key,s)=(None,t) ->exists array index key,Ya s(strlit "al_addrs")array/\Ya s YvL index/\ memory s(YgU array index 8)=panSem.Word key/\ eval s access_key=Some(ValWord key).
Proof.
intro E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "aa");access_key;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "aa")))in Args;[|discriminate].
destruct(eval s access_key)as[loaded|]eqn:Read in Args;[|discriminate].
rewrite address_key_syntax in Read;destruct(Yg4 _ _ _ Read)as(key& ->).
destruct(Yb5m _ _ _ Read)as(p&A&D&Cell).
destruct(Ya7I s(strlit "al_addrs")YvL 8 _ A)as(array&index&B&I&Eq).
injection Eq as ->;exists array,index,key;split;[exact B|split;[exact I|split;[exact Cell|exact Read]]].
Qed.
End Q88.
Module Q7q.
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
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import QgJ.
Local Opaque Yi guestAst evaluate.
Import Qvo QfR Qy5 QCa Q3j Q88 QhC.
Lemma Ybvw {F}(s t:state 64 F)tab cap keys nodes order pos next key heap:mapped s ->Ya s(strlit "aa")tab ->YbeX s tab cap keys nodes order pos next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->eval s access_key=Some(ValWord key) ->w2n key+27<=w2n tab ->evaluate(Y61 access_key,s)=(None,t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Ready&Back&Min&Bound&Count&Occupancy&half&Even)Hp Floor Lim K KeyLow E.
assert(Sep:YAZ tab order cap key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(Ybvt en mid tab heap keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
Qed.
Definition YPq {F}(s:state 64 F)(tab array:word 64) (count:N):=forall j,j<count ->let slot:=YgU array(n2w j)8 in w2n slot+8<=w2n tab/\exists key,memory s slot=panSem.Word key/\w2n key+27<=w2n tab.
Lemma Ybvx {F}(s t:state 64 F)tab array count:YPq s tab array count -> (forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell) ->YPq t tab array count.
Proof.
intros Before Keep j J;destruct(Before j J)as(Low&key&Value&Range).
split;[exact Low|exists key;rewrite Keep by exact Low;auto].
Qed.
Lemma Ybvy {F}(s t:state 64 F)tab array count j:Ya s(strlit "al_addrs")array ->Ya s YvL(n2w j) ->YPq s tab array count ->j<count ->evaluate(Y61 access_key,s)=(None,t) ->exists key,eval s access_key=Some(ValWord key) /\w2n key+27<=w2n tab.
Proof.
intros A I Bound J Run;destruct(Ybvv s t Run)as(a&i&k&Ap&Ip&Mem&K).
unfold Ya in Ap,Ip,A,I;rewrite A in Ap;injection Ap as<-;rewrite I in Ip;injection Ip as<-.
destruct(Bound j J)as(_&key&Value&Low);rewrite Mem in Value;injection Value as<-;exists k;exact(conj K Low).
Qed.
End Q7q.
Module Q89.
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
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qvo QfR QCa Q7q.
Definition Ybvz {F} root(start:state 64 F) (tab:word 64):=forall s,reached root start(Y61 access_key)s ->exists heap,Yn s heap/\w2n tab+88<=w2n heap/\ w2n heap<=w2n Yy/\aligned 3 heap.
Definition Ybw0 {F}(s:state 64 F)tab:=exists array n,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\ YPq s tab array(w2n(n+n2w 1)%w).
End Q89.
Module Q8Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QY Qae Qy5 QPZ Qj8 Qfe QCa Qvo.
Import alignment.
Definition Ybw1 p:=address_mark p||YbeZ p.
Example access_writers_exclusion:forallb(YaF Ybw1 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example access_init_exclusion:forallb(YaF Ybw1 YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybw2 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ybw1 p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU Ybw1 YjX access_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy6 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2o YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel Ybw1 access_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Theorem Ybw3 {F}(start s t:state 64 F)heap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qy5.YSr s ->reached Qy5.YSr s(Y61 access_key)t ->Yn t heap ->aligned 3 heap.
Proof.
intros M Base At Visit Hp;destruct(Ybw2 start t(Y61 access_key)M Base eq_refl(reached_trans _ _ _ _ _ _ At Visit))as(p&Ptr&_&_&A).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-;exact A.
Qed.
Import QaX QbH QwS Qac QQq Qj8 QU.
Theorem Ybw4 {F}(start s:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YSr s ->Ya s(strlit "aa")tab ->sourceBase<=w2n tab.
Proof.
intros M Base Site Aa;destruct access_entry_checks as(Route&Slot).
destruct(YeW _ _ _ _ start s Route(proj1 M)Site)as(u&Before&Steps).
pose proof(path_mapped _ _ _ _ M Before)as Mu;pose proof(proj1 Mu)as C.
destruct(Ybw2 start u YbdD M Base eq_refl Before)as(hp&Hp&Low&Fit&Al).
rewrite(proj2 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Rest).
destruct(Yl0 _ _ _ _ _ _ _ _ u v Route C Edge)as(pc&ls&rt&val&z& (vs&A&L&Tick) &B& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as BP LS RT;subst pc ls rt.
lazymatch type of B with evaluate(_,?st)=_=>set(en:=st)in B end.
destruct(YaaI en z hp(n2w 20)(n2w 64)val C Hp Fit eq_refl eq_refl ltac:(vm_compute;reflexivity)B)as(-> &_).
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(installed:=st)in*end.
assert(Ci:code installed=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C)).
change(follows_route Ybec YbeY installed YSr s)in Rest.
pose proof(Ym5 Ybec Ybeb YbeY YSr(strlit "aa")installed s(proj2 Route)Slot Ci Rest)as Eq.
unfold Ya in Aa;rewrite Aa in Eq;change(Some(ValWord tab)=Some(ValWord hp))in Eq;injection Eq as<-.
exact Low.
Qed.
End Q8Z.
Module Q7V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC Qdb QZ QaI Qy5 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q7q Qaa Qa6.
Definition Ybw5:=Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[increment YvL(n2w 1);panLang.Const(n2w 8)]] :exp 64.
Definition Ybw6:=panLang.Store Ybw5(panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition Ybw7:prog 64:=panLang.Store(Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qak Qde.
Definition YVG:prog 64:=match find_binding(strlit "al_addrs")Yaf with|Some(DecCall _ _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq loop _)))))=>loop|_=>panLang.Skip end.
Lemma Ybw8 array j:w2n array+j*8<dimword 64 ->w2n(YgU array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold YgU;rewrite word_mul_n2w;apply Yo;exact Small. Qed.
Lemma Ybw9 {F}(s t:state 64 F)tab array j key:YPq s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->memory t(YgU array(n2w j)8)=panSem.Word key -> (forall cell,cell<>YgU array(n2w j)8 ->memory t cell=memory s cell) ->YPq t tab array(j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(Ybw8 array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia))as(R&k&V&K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(Ybw8 array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F)a e dst src w:eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->evaluate(panLang.Store a(panLang.Load One e),s)=(None,t) ->memory t dst=panSem.Word w/\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite A in R.
destruct(eval s(panLang.Load One e))as[v|]eqn:L in R;[|discriminate].
destruct(Yg4 s e v L)as(k& ->);pose proof(YmF s e src k S L)as Cell;rewrite Mem in Cell;injection Cell as<-.
exact(proj2(YbQ s t a _ dst w A L Run)).
Qed.
Lemma YbwA {F}(s t:state 64 F)tab array be key:Ya s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->evaluate(Ybw7,s)=(None,t) ->YPq t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Run)as(W&Frame).
assert(Z:YgU array(n2w 0)8=array)by(unfold YgU;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(Ybw9 s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma YbwB {F}(s t:state 64 F)tab array j record key:Ya s(strlit "al_addrs")array ->Ya s YvL(n2w j) ->Ya s(strlit "acc")record ->memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->YPq s tab array(j+1) ->evaluate(Ybw6,s)=(None,t) ->YPq t tab array(j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s Ybw5=Some(ValWord(YgU array(n2w(j+1))8))).
{ cbn[Ybw5 eval extra.OPT_MMAP];rewrite A,(Ybg s _ _ _ I).
unfold YgU;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybg s _ _(n2w 0)Rec)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run)as(W&Keep).
replace(j+2)with((j+1)+1)by lia;apply(Ybw9 s t tab array(j+1)key Old ltac:(lia)Low W Keep).
Qed.
End Q7V.
Module Q9m.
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
Import QU QhS QaM QaX QZ Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qh7.
Import alignment.
Import QwS.
Local Opaque Yi guestAst evaluate.
Import Qvo QfR Qy5 Q6s Q7q Qj8 Q89 Q7V.
Lemma YbwC {F}(s t:state 64 F)m tab base cell:mapped s ->YbdH s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YEC=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route YbeQ Y6P s YSr t ->40<=w2n cell<=w2n m ->memory t cell=memory s cell.
Proof.
intros M Init Aa Ptr Room Path Bounds;destruct Init as(a&keys&ns&ord&A&Low&Ready).
unfold Ya in A;rewrite Aa in A;injection A as<-.
set(p:=n2w(w2n cell-40):word 64).
assert(P:w2n p=w2n cell-40)by(unfold p;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt cell);lia).
assert(Ip:YbdH s p)by(exists tab,keys,ns,ord;split;[exact Aa|split;[lia|exact Ready]]).
pose proof(YbeS s t p base tab M Ip Aa Ptr Room Path)as H.
assert(E:(p+n2w 40)%w=cell).
{ unfold p;rewrite word_add_n2w;replace(w2n cell-40+40)with(w2n cell)by lia;apply n2w_w2n. }
unfold Yl in H;rewrite E in H;exact H.
Qed.
Definition YbwD {F}(s:state 64 F)(tab m:word 64):=exists array n,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\ 40<=w2n array/\w2n array+w2n(n+n2w 1)%w*8<=w2n m/\YPq s tab array(w2n(n+n2w 1)%w).
Lemma YbwE:unique_route YbeQ Ybeb Y6P YSr.
Proof. exact(proj2(proj2(proj2(proj1 access_entry_checks)))). Qed.
Lemma YbwF {F}(s t:state 64 F)tab m base:mapped s ->YbdH s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YEC=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route YbeQ Y6P s YSr t ->YbwD s tab m ->Ybw0 t tab.
Proof.
intros M Init Aa Ptr Room Path(array&n&A&Nl&Low&End&Old).
exists array,n;split;[unfold Ya;rewrite(Ym5 _ _ _ _(strlit "al_addrs")s t YbwE eq_refl(proj1 M)Path);exact A|split].
- unfold Ya;rewrite(Ym5 _ _ _ _(strlit "nal")s t YbwE eq_refl(proj1 M)Path);exact Nl.
- intros j J;destruct(Old j J)as(Geo&k&Cell&Fit);split;[exact Geo|exists k;split;[|exact Fit]].
rewrite(YbwC s t m tab base _ M Init Aa Ptr Room Path);[exact Cell|rewrite Ybw8 by(pose proof(w2n_lt m);lia);lia].
Qed.
End Q9m.
Module QaG3.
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
Import QU QhS Qdc QaM QaX QaO Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe QaA Qdj Qhu Qu1 QFb Qh7 Qae.
Import alignment.
Import QaEf QwS.
Local Opaque Yi guestAst evaluate.
Lemma YbwG {F}(s t:state 64 F)tab keys nodes order:mapped s ->Ya s(strlit "aa")tab ->fresh_layout s tab keys nodes order(n2w 0)20 24 64(n2w 1) ->Yep s tab ->evaluate(warm_sender,s)=(None,t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Lay&H)Empty Run cell Low;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa in Args;destruct(FLOOKUP(locals s)(strlit "sender"));[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
apply(Ybcs en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body).
left;exact Low.
Qed.
Lemma YbwH {F}(s last:state 64 F)tab:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->follows_route[binding_tail;seq_second;seq_second]YbdD s Y6P last ->Ya last(strlit "aa")tab/\forall cell,w2n cell+8<=w2n tab ->memory last cell=memory s cell.
Proof.
intros M Hp Base Lim Al Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Yl0 _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(Ybnd entry z tab val M Hp Lim Body)as Keep.
destruct(YbX1 entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>pose proof(YbwG st t tab keys nodes order(YI _ _ _ _ Body M) (YaT _ _ _) (conj Lay H)Empty E)as End;split;[unfold Ya;rewrite(QaO.Ybf(strlit "aa")warm_sender eq_refl st t _ E Logic.I);apply YaT|intros cell Low;exact(eq_trans(End cell Low)(Keep cell Low))]end.
Qed.
End QaG3.
Module Q9n.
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
Import QU QhS QaM Qa5 QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN Qdz Qhz QtJ QbH Qoa Qh7 Qae.
Import alignment.
Import QwS.
Local Opaque Yi guestAst evaluate.
Import QfR QWT Q8Z Q9m QaG3 Q7V Qac.
Definition YbwI {F}(start:state 64 F):=forall u m tab,reached QG.entry_call start YaeU u ->Ya u(strlit "m")m ->Yn u tab ->w2n m+176<=w2n tab ->YbwD u tab m.
Theorem YbwJ {F}(start last:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->YbwI start ->reached QG.entry_call start Y6P last ->YbdH last m ->Ya last(strlit "m")m ->Ya last(strlit "aa")tab ->YbwD last tab m.
Proof.
intros M Base Inputs At(a&keys&ns&ord&A&Low&Rest)Msg Aa.
unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(YeW _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MsgU:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(Ym5 _ _ _ _ _ u last sender_path_checked sender_keeps_message(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps,Site;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Bind.
destruct(Ybw2 start v YbdD M Base eq_refl Bind)as(hp&Hp&L&H&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(YbdE,u)=(None,v) |- _=>pose proof E as Put end.
destruct(YbwH v last hp(YI _ _ _ _ Put Mu)Hp L H Al Tail)as(Known&Frame).
unfold Ya in Known;rewrite Aa in Known;injection Known as<-.
destruct(Ybm _ _ _ _ Put)as(Loc&Gl).
assert(Hu:Yn u tab)by(unfold Yn in*;rewrite Gl in Hp;exact Hp).
rewrite<-(proj1 address_constructor_syntax)in Site.
destruct(Inputs u m tab Site MsgU Hu Low)as(array&n&Ar&Nl&Min&End&Rows).
exists array,n;split;[unfold Ya;rewrite(Ym5 _ _ _ _(strlit "al_addrs")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Ar|split].
- unfold Ya;rewrite(Ym5 _ _ _ _(strlit "nal")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Nl.
- split;[exact Min|split;[exact End|]];intros j J;destruct(Rows j J)as(Geo&k&Cell&Fit).
split;[exact Geo|exists k;split;[|exact Fit]];rewrite Frame by exact Geo.
rewrite<-Cell;eapply(Ys6 u v _ _(m+n2w 56)%w(w2n m+56)Mu(Ybg _ _ _ _ MsgU)); [rewrite Yo by(pose proof(w2n_lt tab);lia);lia|exact Put|rewrite Ybw8 by(pose proof(w2n_lt m);lia);lia].
Qed.
End Q9n.
Module Qzx.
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
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import QkB Qet Qae Qa9y QdF Qad.
Local Opaque evaluate Yi.
Theorem YbwK {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YuE _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YM2 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYE in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSV st z m 176 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qzx.
Module QaG4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN Qdz Qhz QtJ QaCk QaZ.
Fixpoint message_field_writes(p:prog 64):bool:=match p with|Seq a b=>message_field_writes a&&message_field_writes b|panLang.Skip=>true|Store(Op asm.Add[Var Local key;Const off])_=>bool_decide(key=strlit "m") && (w2n off<? 176) |_=>false end.
Lemma YbwL {F} p:message_field_writes p=true ->forall(s t:state 64 F)m,mapped s ->Ya s(strlit "m")m ->w2n m+176<=dimword 64 ->evaluate(p,s)=(None,t) ->locals t=locals s/\globals t=globals s/\ forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell.
Proof.
induction p;try discriminate.
- intros _ s t msg M T Fit E;rewrite evaluate_eqn in E;injection E as<-;auto.
- destruct e;try discriminate.
destruct l as[|x[|y[|bad rest]]];try discriminate;destruct b;try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate.
cbn[message_field_writes];intros Check s t msg M T Fit E;apply Bool.andb_true_iff in Check as[K Bound].
apply bool_decide_spec in K;subst;apply N.ltb_lt in Bound.
destruct(Ybm _ _ _ _ E)as(Loc&Gl);split;[exact Loc|split;[exact Gl|]].
intros cell Low;match type of E with evaluate(Store(Op _[_;Const ?off])_,_)=_=>rewrite<-(n2w_w2n off)in E;eapply(Ys6 s t _ _(msg+n2w(w2n off))%w(w2n msg)M(Ybg _ _ _ _ T)); [rewrite Yo by lia;lia|exact E|lia]end.
- cbn[message_field_writes];intros Check s t msg M T Fit Run;apply Bool.andb_true_iff in Check as[A B].
destruct(Ya2 _ _ _ _ Run)as(u&First&Second);destruct(IHp1 A s u msg M T Fit First)as(L&G&Prefix).
assert(Tu:Ya u(strlit "m")msg)by(unfold Ya;rewrite L;exact T).
destruct(IHp2 B u t msg(YI _ _ _ _ First M)Tu Fit Second)as(Lt&Gt&Tail).
split;[congruence|split;[congruence|intros cell Low;exact(eq_trans(Tail cell Low)(Prefix cell Low))]].
Qed.
Example installed_message_fields:message_field_writes YbeO=true.
Proof. reflexivity. Qed.
End QaG4.
Module Q3m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC QZ Qy5 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q7q Qa6 Q7V QaB QaZ QbB QeR Qbe QaM Qdx.
Import panProps.
Definition YbwM:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));Panop Mul[Var Local YvL;panLang.Const(n2w 24)]]:exp 64.
Definition YJI:=match YVG with While _ row=>row|_=>panLang.Skip end.
Definition YbwN:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:YJI=Dec(strlit "acc")One YbwM(Seq Ybw6(Seq YbwN YbdN)).
Proof. reflexivity. Qed.
Definition YT3 {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=memory s(tx+n2w 208)%w=panSem.Word records/\ w2n(tx+n2w 208)%w+8<=w2n array/\ forall j,j<count ->let row:=YgU records(n2w j)24 in w2n row+8<=w2n array/\exists k,memory s row=panSem.Word k/\w2n k+27<=w2n tab.
Lemma YbwO {F}(s t:state 64 F)tx records array tab n:YT3 s tx records array tab n -> (forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->YT3 t tx records array tab n.
Proof.
intros(V&Low&Rows)Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B&k&K&L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma YbwP {F}(s:state 64 F)tx records j v:Ya s(strlit "tx")tx ->Ya s YvL(n2w j) ->memory s(tx+n2w 208)%w=panSem.Word records ->eval s YbwM=Some v ->v=ValWord(YgU records(n2w j)24).
Proof.
intros T I Cell V;destruct(YBt s _ _ _ V)as(p&q&L&Scale& ->).
pose proof(YmF _ _ _ _(Ybg s _ _ _ T)L)as W;rewrite Cell in W;injection W as<-.
cbn[eval extra.OPT_MMAP]in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q))in Scale;injection Scale as<-;reflexivity.
Qed.
Theorem YbwQ {F}(s t:state 64 F)tx records array tab n j:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YvL(n2w j) ->YT3 s tx records array tab n ->YPq s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->evaluate(YJI,s)=(None,t) ->YT3 t tx records array tab n/\YPq t tab array(j+2) /\ Ya t YvL(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(YdW _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
destruct Rows as(C&Low&All);pose proof(YbwP s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya2 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya2 _ _ _ _ Tail)as(z&Bump&Next).
destruct(YcZ _ _ _ _ Bump)as(w&_& ->);destruct(YcZ _ _ _ _ Next)as(w2&_& ->).
pose proof(All j J)as(_&key&Cell&KeyLow).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en YvL(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(YgU records(n2w j)24))by apply YaT.
pose proof(YbwB en u tab array j _ key Ae Ie Re Cell ltac:(lia)KeyLow Old Put)as Extended.
assert(Dst:eval en Ybw5=Some(ValWord(YgU array(n2w(j+1))8))).
{ cbn[Ybw5 eval extra.OPT_MMAP];rewrite Ae,(Ybg en _ _ _ Ie),word_add_n2w.
unfold YgU;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybg en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(_&Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite Ybw8 in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(YbwO s u tx records array tab n(conj C(conj Low All))Below)|split;[exact Extended|]].
pose proof(Yhx YvL YJI 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Q3m.
Module Q2m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QaO Qy5 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q7q Qa6 Q7V QaM QdO.
Import panProps.
Import Q3m QaO.
Definition YbwR:=Cmp asm.Less(Var Local YvL)(Var Local(strlit "nal")):exp 64.
Lemma YbwS {F}(s:state 64 F)j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->j<=n ->n<INT_MIN 64 ->Ya s YvL(n2w j) ->Ya s(strlit "nal")(n2w n) ->eval s YbwR=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn[eval YbwR];rewrite I,Nl;cbn[ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct(N.leb_spec(INT_MIN 64)j);[lia|];destruct(N.leb_spec(INT_MIN 64)n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem YbwT {F} tx records array tab n:forall j(s t:state 64 F),Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YvL(n2w j) ->Ya s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->YT3 s tx records array tab n ->YPq s tab array(j+1) ->evaluate(YVG,s)=(None,t) ->YPq t tab array(n+1).
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t T A I Nl J Room Rows Old Run.
assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
change(evaluate(While YbwR YJI,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YbwS s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;replace n with j by lia;exact Old. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YJI,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfF YJI eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(YbwQ(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru&Bu&Iu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YJI eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaO.Ybf(strlit "al_addrs")YJI eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaO.Ybf(strlit "nal")YJI eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
apply(IH(clock u)ltac:(lia) (j+1)u eq_refl t Tu Au Iu Nu ltac:(lia)Room Ru);[replace(j+1+1)with(j+2)by lia;exact Bu|exact Run].
Qed.
End Q2m.
Module QaG5.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaP QT QN QU.
Open Scope N_scope.
Import QaZ QaY Qgn QfR QbB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8Q QJH Qi4 Qa8R.
Lemma YbwU {F}(s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->n<dimword 64 ->eval s(fst(fst Ya14))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybg _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem YbwV {F} base n:forall(s t:state 64 F)i,code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(Y1E,s)=(None,t) ->exists stop,Ya t(strlit "i")(n2w stop) /\stop<=n/\n-stop<136/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ forall frame,YiA(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t i C Nw I B Le Fit E;unfold Y1E in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YbwU s n i Nw I Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ytb hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YGI]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya2 _ _ _ _ Body)as(v&Call&Next).
pose proof(Yig _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body)as Dec.
destruct(YcZ _ _ _ _ Next)as(w&V& ->);rewrite(Ybg _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(j:=(i+136)mod dimword 64).
assert(Cast:(n2w j:word 64)=n2w(i+136))by(unfold j;pose proof(n2w_w2n(n2w(i+136):word 64))as R;rewrite w2n_n2w in R;exact R).
rewrite<-Cast in Inext;apply N.eqb_neq in Tick;change(clock next<=clock s-1)in Dec.
destruct(IH(clock next)ltac:(lia)next eq_refl t j(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)Inext ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists k;split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIk(dec_clock s)v(local_arg "stp")YGI base C B Call frame D Own).
Qed.
End QaG5.
Module Q9C.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaP QT QN QU.
Open Scope N_scope.
Import QaY Qgn QfR Qa1 QaD QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA Qi4 Qrl Qbb.
Import QeZ ProtectedGlobal Qa2.
Import alignment.
Import Qgc Qa8S QN Qv1 QaG5.
Lemma YbwW {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1D,s)=(Some(panSem.Return ret),t) ->forall frame,Yy8 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(YdA Y1E Ya1A entry last ret(fun a b v R=>Ytb Y1E eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbwV st n entry u 0 C Ns Z S ltac:(lia)Fit Loop)as(stop&Idx&Le&Small&Other&W).
pose proof(YbN(strlit "keccak_pad")_(@YbK F _ 6)Y1E eq_refl entry u None C Loop)as Gu.
refine(YbJ9 u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbIy frame st Rs(proj1 P))Own).
Qed.
Theorem YbwX {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->forall frame,Yy8 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0l Ya1D))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaE Ya0l _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbJ7 entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(Yig _ _ _ _ Clear)as Lu.
refine(YbwW u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbIn entry u _ _ W frame(proj1 P)Own).
Qed.
Lemma YbwY {F} (s t:state 64 F)src len dst st pad out n:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,Yy8 frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(YbwX entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YbwZ {F}(s t:state 64 F)src len dst:code s=Yi ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s src)as[x|]in Args;[|discriminate Args].
destruct(eval s len)as[y|]eqn:L in Args;[|discriminate Args];destruct(eval s dst)as[z|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End Q9C.
Module QaG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q7q Qa6 Q7V QaM Qak Qde.
Import panProps.
Import QaX QJ QaP QeZ Qgc Q7V.
Import alignment.
Import Q9C.
Definition Ybwa(array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n/\cell=YgU array(n2w j)8;holds:=fun mem=>forall j,j<n ->let slot:=YgU array(n2w j)8 in w2n slot+8<=w2n bound/\exists k,mem slot=panSem.Word k/\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J)as(Low&k&W&K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
Lemma Ybwb array bound n st pad out:w2n st+200<=w2n array ->w2n pad+136<=w2n array ->w2n array+n*8<=w2n out ->Yy8(Ybwa array bound n)st pad out.
Proof.
intros State Pad End;unfold Yy8,YiA;cbn[cells Ybwa].
repeat split;intros a(j&J& ->)Over;pose proof(Ybw8 array j ltac:(pose proof(w2n_lt out);lia))as V;unfold YnO in Over;lia.
Qed.
Definition Ybwc:prog 64:=match find_binding(strlit "txh")Yaf with|Some(DecCall _ _ _ _(Seq h _))=>h|_=>panLang.Skip end.
Definition Ybwd:=RField 1(Var Local(strlit "enc")):exp 64.
Lemma Ybwe {F}(s t:state 64 F)array bound count st pad out:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "txh")out ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n array ->w2n pad+136<=w2n array ->w2n array+count*8<=w2n out ->w2n out+32<=dimword 64 ->YPq s bound array count ->evaluate(Ybwc,s)=(None,t) ->YPq t bound array count.
Proof.
intros C St Pad O As Ap Rs Rp End Ro Old Run.
destruct(YbwZ s t(RField 0(Var Local(strlit "enc")))Ybwd(Var Local(strlit "txh"))C Run)as(w&Len).
pose proof(w2n_lt w)as Small;rewrite<-(n2w_w2n w)in Len.
apply(YbwY s t(RField 0(Var Local(strlit "enc")))Ybwd(Var Local(strlit "txh"))st pad out(w2n w)C St Pad O Len Small As Ap ltac:(pose proof(w2n_lt array);lia)ltac:(pose proof(w2n_lt array);lia)Ro Run(Ybwa array bound count) (Ybwb array bound count st pad out Rs Rp End)Old).
Qed.
End QaG6.
Module Q17.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qy5 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q7q Qa6 QaN Q7V Qbe QaM Qak Qde.
Import panProps.
Import Q3m Q2m QaX QJ Qbe.
Definition YvN:=match find_binding(strlit "al_keys")Yaf with Some b=>b|_=>panLang.Skip end.
Definition YZh:=match find_binding(strlit "al_addrs")Yaf with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybwf:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:YZh=Seq Ybw7(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YvL One(panLang.Const(n2w 0))(Seq YVG YvN))).
Proof. reflexivity. Qed.
Theorem Ybwg {F}(s t:state 64 F)tx records array tab n be key:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->YT3 s tx records array tab n ->follows_route Ybwf YZh s YvN t ->YPq t tab array(n+1).
Proof.
intros T A Nl Be Cell Low Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst.
match goal with E:evaluate(Ybw7,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(YbwA s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(_&Keep).
assert(Ru:YT3 u tx records array tab n)by(apply(YbwO s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
destruct(Ybm _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YVG,?st)=(None,?last) |- _=>apply(YbwT tx records array tab n 0 st last);[apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact T]]|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaT|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|apply N.le_0_l|exact Room|exact Ru|exact First|exact E]end.
Qed.
End Q17.
Module QaG7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM Qde QaX Qa3 Qa6 Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaN Qdy QaI Qhz QtJ Qbo Qoa Qh7.
Import alignment.
Import Qag Qb9.
Local Opaque Yi guestAst evaluate.
Import QfR Q7q Q7V QaZ QaG6 QaP.
Definition Ybwh:=match find_binding(strlit "txh")Yaf with Some p=>p|_=>panLang.Skip end.
Definition Ybwi:=match Ybwh with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Ybwj:=[binding_tail;seq_second;seq_second;seq_second;seq_second;seq_second].
Definition Ybwk:=YJ9 YbSs YQc.
Lemma Ybwl:unique_route Ybwj Ybwk Ybwh Y0T.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybwm:=YdB(map strlit["keccak256";"keccak_absorb_block";"keccak_f1600";"memzero";"memcpy"]).
Lemma Ybwn:forallb(entry_ok(strlit "heap_ptr")Ybwm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ybwo:= [(176,loc "txh");(184,RField 0(loc "intrinsic"));(192,RField 1(loc "intrinsic"))].
Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail)end.
Definition Ybwp {F}(s:state 64 F)(fs:list(N*exp 64)):=forall off e,In(off,e)fs ->exists w,forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w).
Lemma Ybwq:before_mark Ybwk Ybwi=Seq Ybwc(write_receipt_fields Ybwo).
Proof. reflexivity. Qed.
Lemma Ybwr {F} fs(s t:state 64 F)te array bound count:Ya s(strlit "te")te ->Ybwp s fs ->(forall off e,In(off,e)fs ->off<200) ->w2n te+200<=w2n array ->w2n array+count*8<=w2n bound ->evaluate(write_receipt_fields fs,s)=(None,t) ->YPq s bound array count ->YPq t bound array count.
Proof.
revert s;induction fs as[|[off e]fs IH];intros s Te Values Sizes Room End Run Old.
- cbn[write_receipt_fields]in Run;destruct(Ya2 _ _ _ _ Run)as(u&A&B);rewrite evaluate_eqn in A,B;injection A as<-;injection B as<-;exact Old.
- destruct(Ya2 _ _ _ _ Run)as(u&Put&Tail);destruct(Values off e(or_introl eq_refl))as(w&Vw);pose proof(Vw s eq_refl)as W.
pose proof(YbQ s u _ _ _ _(Ybg _ _ _ _ Te)W Put)as(_&_&Keep).
destruct(Ybm _ _ _ _ Put)as(Loc&Gl).
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite Loc;exact Te).
assert(Offset:off<200)by(exact(Sizes off e(or_introl eq_refl))).
apply(IH u Tu);[|intros o v V;exact(Sizes o v(or_intror V))|exact Room|exact End|exact Tail|].
+intros o v V;destruct(Values o v(or_intror V))as(k&K).
exists k;intros z L;apply K;congruence.
+intros j J;destruct(Old j J)as(L&k&K&Low);split;[exact L|exists k;split;[|exact Low]].
rewrite Keep;[exact K|intro Eq;pose proof(Ybw8 array j ltac:(pose proof(w2n_lt bound);lia))as Pos;rewrite Eq,Yo in Pos by(pose proof(w2n_lt array);lia);lia].
Qed.
End QaG7.
Module QaG8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qdy Qhz QtJ QbH Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaG7 Q5j.
Definition Ybws(p:prog 64):=match p with DecCall k _ f[Const b](Seq(Call _ h _)_)=>bool_decide(k=strlit "txh")&&bool_decide(f=strlit "alloc")&&bool_decide(b=n2w 32)&&bool_decide(h=strlit "keccak256")|_=>false end.
Definition Ybwt:=spine_route Ybws validated_tail.
Example validated_hash_route:unique_route(binding_tail::Ybwt)Ybws Yaey Ybwh/\ slot_route(strlit "intrinsic")Ybwt validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaG8.
Module QaG9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaG7 Q5j QhR QaG8.
Lemma Ybwu {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start Ybwh s ->exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMo regular floor).
Proof.
intros C At;destruct validated_hash_route as(Route&Frame).
destruct(YeW _ _ _ _ _ _ Route C At)as(en&Site&q&b& [= <-] &Edge&Tail).
pose proof(YJ _ _ C _ _ Site)as Ce.
destruct(Yl0 _ _ _ _ _ _ _ _ en b Route Ce Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(Yh guestFn_validate_transaction,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YaMp(set_locals ls(dec_clock en))z val Ce Body)as(g&reg&fl&_& -> &_).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
exists reg,fl;rewrite(Ym5 Ybwt Ybws validated_tail Ybwh(strlit "intrinsic")bound s(proj2 Route)Frame(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ce)Tail).
unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ybwv {F}(s:state 64 F)out regular floor:Ya s(strlit "txh")out ->FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMo regular floor) ->Ybwp s Ybwo.
Proof.
intros O I off e[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]].
- exists out;intros u L;unfold loc;cbn[eval];rewrite L;exact O.
- exists regular;intros u L;cbn[eval loc];rewrite L,I;reflexivity.
- exists(n2w 0);intros u L;cbn[eval loc];rewrite L,I;reflexivity.
Qed.
End QaG9.
Module QaGA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qdy Qhz QtJ Qcx QeE QbH Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Q9m Qac Q9n Qzx QaG4 QaCk.
Definition Ybww {F}(start:state 64 F):=forall en msg,reached QG.entry_call start Y0T en ->Yn en msg ->YbwD en msg msg.
Theorem Ybwx {F}(start:state 64 F):mapped start ->Ybww start ->YbwI start.
Proof.
intros M Inputs s msg tab At Msg Hp Room.
destruct(YeW _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(YbwK(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Keep).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ B Me).
pose proof(Ym5 _ _ _ _(strlit "m")b s YbeP(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaT;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(Inputs en m Site Ptr)as(array&n&A&Nl&Min&End&Old).
assert(Ar:Ya b(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Nb:Ya b(strlit "nal")n)by(apply Yat;[discriminate|exact Nl]).
exists array,n;split;[unfold Ya;rewrite(Ym5 _ _ _ _(strlit "al_addrs")b s YbeP eq_refl(proj1 Mb)Path);exact Ar|split].
- unfold Ya;rewrite(Ym5 _ _ _ _(strlit "nal")b s YbeP eq_refl(proj1 Mb)Path);exact Nb.
- split;[exact Min|split;[exact End|]].
pose proof(YtA _ _ _ _ _ b s YbeP(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfM _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(YbeO,b)=(None,last))in Run.
pose proof(f_equal fst Eq)as Out;change(memory last=memory s)in Out.
assert(Small:w2n m+176<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbwL _ installed_message_fields b last m Mb Mm Small Run)as(_&_&Frame).
intros j J;destruct(Old j J)as(Low&k&Cell&Bound);split;[lia|exists k;split;[|lia]].
rewrite<-Out,Frame by exact Low;exact(eq_trans(Keep Small _ Low)Cell).
Qed.
End QaGA.
Module QJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp Qan QlY Qcr QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QPZ.
Import alignment.
Import QtW Qan QlY QcT Qcr.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "alloc") &&List.existsb(fun name=>bool_decide(name=k))(map strlit["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(YaF transaction_array_mark YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site transaction_array_mark YKO a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaF transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaF transaction_array_mark YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU transaction_array_mark YjX array_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy6 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2o YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QJj.
Module QaGB.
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
Import QU QhS QaM QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QeZ Q17 QaY QaZ Qt7 Qh4 Qaa QU QbB.
Import asm.
Definition Ybwy:=match YvN with|DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ inner)_)))))_)))=>inner|_=>panLang.Skip end.
Definition Ybwz:=indexed_address(strlit "al_keys")(strlit "k")52.
Definition Ybx0:exp 64:=Op Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)].
Definition Ybx1:=match Ybwy with Seq(panLang.Call _ _[_;a;_])(Seq(panLang.Call _ _[_;b;_])_) =>(a,b)|_=>(panLang.Const(n2w 0),panLang.Const(n2w 0))end.
Definition Ybx2(x:mlstring):prog 64:=panLang.Assign Local x(increment x(n2w 1)).
Example key_copy_shape:Ybwy=Seq(copy_call Ybwz(fst Ybx1)(panLang.Const(n2w 20))) (Seq(copy_call Ybx0(snd Ybx1)(panLang.Const(n2w 32))) (Seq(Ybx2(strlit "k"))(Ybx2(strlit "j")))).
Proof. reflexivity. Qed.
Definition Ybx3(keys:word 64)(k:N):=w2n keys+52*k<=heapEnd+32.
Theorem Ybx4 {F}(s t:state 64 F)keys k:mapped s ->Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->Ybx3 keys k ->evaluate(Ybwy,s)=(None,t) ->Ya t(strlit "k")(n2w(k+1)) /\Ybx3 keys(k+1) /\ forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys K Room Run;unfold Ybx3 in*;rewrite key_copy_shape in Run.
destruct(Ya2 _ _ _ _ Run)as(u&One&Tail);destruct(Ya2 _ _ _ _ Tail)as(v&Two&Rest).
destruct(Ya2 _ _ _ _ Rest)as(w&Inc&Next).
set(base:=YgU keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,YgU;rewrite word_mul_n2w;apply Yo;change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia).
assert(D:eval s Ybwz=Some(ValWord base))by(exact(YuZ s _ _ _ _ _ Keys K)).
destruct(Qh4.copy_call_range s u Ybwz(fst Ybx1) (panLang.Const(n2w 20))base 20(proj1 M)D eq_refl eq_refl ltac:(change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia)One)as(Lu&W1).
assert(Du:eval u Ybwz=Some(ValWord base))by(apply YuZ;unfold Ya;rewrite Lu;assumption).
assert(D2:eval u Ybx0=Some(ValWord(base+n2w 20)%w)).
{ unfold Ybx0;cbn[eval extra.OPT_MMAP];rewrite Lu;unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yo;change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia).
pose proof(YI _ _ _ _ One M)as Mu.
destruct(Qh4.copy_call_range u v Ybx0(snd Ybx1) (panLang.Const(n2w 32))_ 32(proj1 Mu)D2 eq_refl eq_refl ltac:(change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia)Two)as(Lv&W2).
assert(Writable:YJG(base+n2w 20)%w).
{ apply NNPP;intro No;pose proof(Ya3f u Ybx0(snd Ybx1)_ Mu D2 No)as Fail;unfold fails in Fail;change(evaluate(discard "memcpy" [Ybx0;snd Ybx1;panLang.Const(n2w 32)],u)=(None,v))in Two;rewrite Two in Fail;exact Fail. }
unfold YJG in Writable.
destruct(YcZ _ _ _ _ Inc)as(kw&Vk& ->);destruct(YcZ _ _ _ _ Next)as(jw&Vj& ->).
assert(Kv:Ya v(strlit "k")(n2w k))by(unfold Ya;rewrite Lv,Lu;exact K).
rewrite(Ybg _ _ _ _ Kv),word_add_n2w in Vk;injection Vk as<-.
split;[apply Yat;[discriminate|apply YaT]|split;[lia|]].
intros a Low;change(memory v a=memory s a);rewrite W2,W1 by(left;lia);reflexivity.
Qed.
End QaGB.
Module Q7c.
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
Import QU QhS QaM QaX QaO Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Q17 QaZ QU QbB.
Import asm.
Import QaGB QzO QaB QXv Q3m.
Definition YZX:=match YvN with DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _ row)_)))=>row|_=>panLang.Skip end.
Definition Ybx5:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nal")):exp 64.
Definition Ybx6:=Cmp Less(Var Local(strlit "j"))(Var Local(strlit "ns")):exp 64.
Definition Ybx7 {F}(initial:state 64 F)(keys:word 64)(s:state 64 F):=mapped s/\Ya s(strlit "al_keys")keys/\(exists k,Ya s(strlit "k")(n2w k) /\Ybx3 keys k) /\ forall a,w2n a+8<=w2n keys ->memory s a=memory initial a.
Lemma Ybx8 {F}(initial s t:state 64 F)keys:Ybx7 initial keys s ->mapped t ->FLOOKUP(locals t)(strlit "al_keys")=FLOOKUP(locals s)(strlit "al_keys") ->FLOOKUP(locals t)(strlit "k")=FLOOKUP(locals s)(strlit "k") ->memory t=memory s ->Ybx7 initial keys t.
Proof. intros(_&A& (k&K&R) &W)M Ak Kk Mem;split;[exact M|split;[unfold Ya;rewrite Ak;exact A|split;[exists k;unfold Ya;rewrite Kk;auto|intros a L;rewrite Mem;exact(W a L)]]]. Qed.
Lemma Ybx9 {F}(initial s t:state 64 F)keys:Ybx7 initial keys s ->evaluate(While Ybx6 Ybwy,s)=(None,t) ->Ybx7 initial keys t.
Proof.
apply(YbnV(Ybx7 initial keys)Ybx6 Ybwy eq_refl(fun _ H=>H)).
intros u v(M&Keys& (k&K&R) &W)Run.
destruct(Ybx4 u v keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaO.Ybf(strlit "al_keys")Ybwy eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma YbxA {F}(initial s t:state 64 F)keys:Ybx7 initial keys s ->evaluate(While Ybx5 YZX,s)=(None,t) ->Ybx7 initial keys t.
Proof.
apply(YbnV(Ybx7 initial keys)Ybx5 YZX eq_refl(fun _ H=>H)).
intros u v Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One YbwM(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Ybx6 Ybwy)(Ybx2(strlit "i"))))),u)=(None,v))in Run.
destruct(YdW _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(YdW _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(YdW _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya2 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:Ybx7 initial keys st)by(apply(Ybx8 initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybx9 initial _ d keys E Loop)as Mid.
destruct(YcZ _ _ _ _ Next)as(w&V& ->).
apply(Ybx8 initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb17 by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.
End Q7c.
Module Q8D.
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
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Q17 QU QbB.
Import asm.
Import QaGB Q7c.
Definition YbxB:=match YvN with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YQy:=match YbxB with Dec _ _ _(Seq _(Seq _ rest))=>rest|_=>panLang.Skip end.
Definition YbxC:=[declaration_tail;seq_second;seq_second].
Lemma YbxD:YbxB=Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Ybx5 YZX)YQy)).
Proof. reflexivity. Qed.
Theorem YbxE {F}(s t:state 64 F)keys:mapped s ->Ya s(strlit "al_keys")keys ->w2n keys<=w2n Yy ->follows_route YbxC YbxB s YQy t ->forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys Fit Path;rewrite YbxD in Path.
destruct Path as(q&u& [= <-] &K0&q2&v& [= <-] &SetI&q3&w& [= <-] &Loop&_& ->).
inversion K0;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion SetI;subst;match goal with E:evaluate(panLang.Assign _ _ _,_)=(None,_)|-_=>destruct(YcZ _ _ _ _ E)as(iv&_& ->)end.
inversion Loop;subst.
lazymatch goal with E:evaluate(While Ybx5 YZX,?st)=(None,?last)|-_=>assert(I:Ybx7 s keys st); [split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Keys]]|split;[exists 0;split;[apply Yat;[discriminate|apply YaT]|unfold Ybx3;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia]|reflexivity]]]|exact(proj2(proj2(proj2(YbxA s st last keys I E))))]end.
Qed.
End Q8D.
Module Q3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q7q Qa6 Qax Qbe QaM Qak.
Import panProps.
Import Q3m QaX QJ Qbe Q17 QbH Qad Qae.
Import alist.
Definition YbxF:=Panop Mul[increment(strlit "nal")(n2w 1);panLang.Const(n2w 8)]:exp 64.
Definition Yoi:=DecCall(strlit "al_addrs")One(strlit "alloc")[YbxF]YZh.
Example address_array_route:unique_route(binding_tail::Ybwf)(Yfv "al_keys")Yoi YvN.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbxG {F}(s u:state 64 F)array n:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->child_run Yoi s YZh u ->let stop:=Yab array(n2w((n+1)*8))in Ya u(strlit "al_addrs")array/\w2n array+(n+1)*8<=w2n stop/\w2n stop<=w2n Yy/\ memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord stop) /\ locals u=locals s|+ (strlit "al_addrs",ValWord array).
Proof.
intros C H Fit Nl Small Edge;destruct(Yl0 _ _ _ _ _ _ _ _ s u address_array_route C Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
assert(Bytes:eval s YbxF=Some(ValWord(n2w((n+1)*8)))).
{ cbn[YbxF eval extra.OPT_MMAP];rewrite(Ybg _ _ _ _ Nl);change(Some(ValWord((((n2w n:word 64)+n2w 1)*n2w 8)%w))=Some(ValWord(n2w((n+1)*8))));rewrite word_add_n2w,word_mul_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdX st z _ ret C eq_refl Call)as(p&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by exact Small.
cbn zeta;split;[apply YaT|split;[exact Space|split;[exact Lim|split;[exact Mem|split;[exact G|reflexivity]]]]].
Qed.
Theorem YbxH {F}(s t:state 64 F)tx records array tab n be key:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n(Yab array(n2w((n+1)*8)))<=w2n tab ->YT3 s tx records array tab n ->follows_route(binding_tail::Ybwf)Yoi s YvN t ->YPq t tab array(n+1).
Proof.
intros C H Fit Small T Nl Be Cell Low End Rows(q&u& [= <-] &Edge&Path).
destruct(YbxG s u array n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
apply(Ybwg u t tx records array tab n be key);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- unfold YT3 in*;rewrite Mem;exact Rows.
Qed.
End Q3b.
Module Qfj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp Qan QlY Qcr QlJ QG QbI QkC Qaq Qch.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qch Qaq QbI Qav Qfe.
Import alignment.
Import Qan QlY QJj Qak QaS Qcr Qpa.
Definition YmR(f:funname):=negb(bool_decide(f=strlit "main")).
Example permanent_sponge_checks:forallb(YaF YmI YmR)(functions guestAst)=true/\ excludes_site YmI YmR YFj=true/\ check_marks[]YFj=true/\Yg5 YFj=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbxI {F}(s a b c:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(YgB,s)=(None,a) ->evaluate(Ynl,a)=(None,b) ->evaluate(YnR,b)=(None,c) ->YaK(w2n YG)(globals c).
Proof.
intros M Base Mem Sha Sponge.
pose proof(YI _ _ _ _ Mem M)as Ma;pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbLI s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(YbLJ a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
destruct(YbM _ _ _ _ _ Sponge Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "keccak_init")=Some([],(Yh guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbJJ(set_locals ls(dec_clock b))z _ val(proj1 Mb)Hb ltac:(vm_compute;discriminate)Call)as(_&Ptr&_).
exists YG;split;[exact Ptr|split;[apply N.le_refl|vm_compute;discriminate]].
Qed.
Theorem YbxJ {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnQ YFj c(w2n YG)Cc _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End Qfj.
Module QaGC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qbo Qcx QeE QbH Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Q17 QaG7 Q3b.
Lemma YbxK {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::Ybwf)Yoi s YvN t ->Ya t(strlit "al_addrs")hp/\ Ya t(strlit "nal")(n2w n) /\ Yn t(Yab hp(n2w((n+1)*8))) /\ w2n hp+(n+1)*8<=w2n(Yab hp(n2w((n+1)*8))).
Proof.
intros C H Fit Nl Small(q&u& [= <-] &Edge&Path).
destruct(YbxG s u hp n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
assert(Cu:code u=Yi)by exact(YfB _ _ _ _ C Edge).
pose proof(proj2 address_array_route)as Route.
split;[unfold Ya;rewrite(Ym5 Ybwf(Yfv "al_keys")YZh YvN(strlit "al_addrs")u t Route eq_refl Cu Path);exact A|split].
- unfold Ya;rewrite(Ym5 Ybwf(Yfv "al_keys")YZh YvN(strlit "nal")u t Route eq_refl Cu Path),L,FLOOKUP_UPDATE;exact Nl.
- split;[|exact Room].
pose proof(YtA Ybwf(Yfv "al_keys") (Yfv "al_keys")YZh YvN u t Route eq_refl Cu Path)as Pre.
destruct(YfM _ _ _ _ _ Pre)as(z&Run&Eq).
pose proof(Yap _ _ Ybwn(before_mark(Yfv "al_keys")YZh,u)Cu eq_refl _ _ Run)as Glob.
pose proof(f_equal snd Eq)as Gz;change(globals z=globals t)in Gz.
unfold Yn;rewrite<-Gz;change(FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals u)(strlit "heap_ptr"))in Glob;rewrite Glob,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaGC.
Module QaGD.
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
Import QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qbo Qcx QeE QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Q17 QaG7.
Import asm.
Import Q8D QeR.
Definition YbxL(p:prog 64):=match p with Seq(panLang.Store _(Var Local nm))_=>bool_decide(nm=strlit "al_addrs")|_=>false end.
Lemma YbxM:unique_route(binding_tail::YbxC)YbxL YvN YQy.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YbxN {F}(s t:state 64 F)keys:mapped s ->Yn s keys ->w2n keys<=w2n Yy ->follows_route(binding_tail::YbxC)YvN s YQy t -> (forall a,w2n a+8<=w2n keys ->memory t a=memory s a) /\exists stop,Yn t stop/\w2n keys<=w2n stop<=w2n Yy.
Proof.
intros M H Fit(q&u& [= <-] &Edge&Path).
destruct(Yl0 _ _ _ _ _ _ _ _ s u YbxM(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YBt _ _ _ _ V)as(p&r&_&_& ->).
unfold lookup_code in L;rewrite(proj1 M),YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdX st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Call M).
split.
- intros a Low;rewrite(YbxE b t keys Mb(YaT _ _ _)Fit Path a Low);exact(f_equal(fun mem=>mem a)Mem).
- pose proof(proj2 YbxM)as Route.
pose proof(YtA YbxC YbxL YbxL YbxB YQy b t Route eq_refl(proj1 Mb)Path)as Pre.
destruct(YfM _ _ _ _ _ Pre)as(last&Run&Eq).
pose proof(Yap _ _ Ybwn(before_mark YbxL YbxB,b) (proj1 Mb)eq_refl _ _ Run)as Gl.
pose proof(f_equal snd Eq)as Et;change(globals last=globals t)in Et.
exists(Yab keys(p+r)%w);split;[unfold Yn;rewrite<-Et;change(FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in Gl;rewrite Gl,G,FLOOKUP_UPDATE;reflexivity|specialize(Space Fit);lia].
Qed.
End QaGD.
Module QaGE.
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
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qdy Qhz QtJ Qbo Qcx QeE QbH Qoa Qbe Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR Q7q Qac QaG6 QaP QaG7 QaY QaZ QhR QaG9 QaGA QJj Qan.
Definition YbxO {F}(s:state 64 F)(out:word 64):=exists array n te,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\Ya s(strlit "te")te/\ w2n YG<=w2n array/\w2n array+w2n(n+n2w 1)%w*8<=w2n out/\YPq s out array(w2n(n+n2w 1)%w) /\w2n te+200<=w2n array.
Definition YbxP {F}(start:state 64 F):=forall s out,reached QG.entry_call start Ybwh s ->Yn s out ->YbxO s out.
Lemma YbxQ:forall off e,In(off,e)Ybwo ->off<200.
Proof. intros off e[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];lia. Qed.
Lemma YbxR:spine_check(tl Ybwj)Ybwk Ybwk Ybwi=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbxS {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YbxP start ->Ybww start.
Proof.
intros M Base Inputs last msg At Msg;destruct(YeW _ _ _ _ _ _ Ybwl(proj1 M)At)as(en&Site&q&v& [= <-] &Edge&Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yl0 _ _ _ _ _ _ _ _ en v Ybwl(proj1 Me)Edge)as(pc&ls&rt&ret&mid& (vs&Args&Look&Tick) &Call& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdX st mid(n2w 32)ret(proj1 Me)eq_refl Call)as(out&Hp&Space&Lim& -> &Mem&G)end.
destruct(Inputs en out Site Hp)as(array&n&te&A&Nl&T&Min&End&Old&TeLow).
destruct(transaction_sponge_workspace start en Ybwh M Base eq_refl Site)as(St&Pad&As&Ap&Above&Stop).
set(st:=Yc1)in*;set(pad:=Yc0)in*.
assert(Rs:w2n st+200<=w2n array)by lia;assert(Rp:w2n pad+136<=w2n array)by lia.
destruct(transaction_array_heap start en Ybwh M Base eq_refl Site)as(h&Hh&_&Fit&_).
change(Yn en out)in Hp;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
specialize(Space Fit);change(w2n out+32<=w2n(Yab out(n2w 32)))in Space.
destruct(Ybwu start en(proj1 M)Site)as(regular&floor&Intr).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Call Me).
assert(Ob:Ya b(strlit "txh")out)by apply YaT.
assert(Tb:Ya b(strlit "te")te)by(apply Yat;[discriminate|exact T]).
assert(Stb:FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord st))by(change(globals b)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(Pb:FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals b)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(Ib:FLOOKUP(locals b)(strlit "intrinsic")=Some(YaMo regular floor))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Intr).
pose proof(YtA(tl Ybwj)Ybwk Ybwk Ybwi Y0T b last(proj2 Ybwl)YbxR(proj1 Mb)Path)as Prefix.
destruct(YfM _ _ _ _ _ Prefix)as(z&Run&Eq).
change(evaluate(before_mark Ybwk Ybwi,b)=(None,z))in Run.
rewrite Ybwq in Run;destruct(Ya2 _ _ _ _ Run)as(u&Hash&Fields).
pose proof(Yap _ _ Ybwn(Seq Ybwc(write_receipt_fields Ybwo),b) (proj1 Mb)eq_refl _ _ Run)as GH.
pose proof(f_equal snd Eq)as Gz;change(globals z=globals last)in Gz.
change(FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals mid)(strlit "heap_ptr"))in GH.
unfold Yn in Msg;rewrite Gz,Msg,G,FLOOKUP_UPDATE in GH;injection GH as ->.
pose proof(Yig _ _ _ _ Hash)as Lu.
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite Lu;exact Tb).
assert(Ou:Ya u(strlit "txh")out)by(unfold Ya;rewrite Lu;exact Ob).
assert(OldB:YPq b out array(w2n(n+n2w 1)%w))by(unfold YPq;change(memory b)with(memory mid);rewrite Mem;exact Old).
pose proof(Ybwe b u array out _ st pad out(proj1 Mb)Stb Pb Ob As Ap Rs Rp End ltac:(pose proof(w2n_lt(Yab out(n2w 32)));lia)OldB Hash)as Hashed.
pose proof(Ybwr _ u z te array out _ Tu(Ybwv u out regular floor Ou ltac:(rewrite Lu;exact Ib))YbxQ TeLow End Fields Hashed)as Written.
exists array,n;split;[unfold Ya;rewrite(Ym5(tl Ybwj)Ybwk Ybwi Y0T(strlit "al_addrs")b last(proj2 Ybwl)eq_refl(proj1 Mb)Path);apply Yat;[discriminate|exact A]|split].
- unfold Ya;rewrite(Ym5(tl Ybwj)Ybwk Ybwi Y0T(strlit "nal")b last(proj2 Ybwl)eq_refl(proj1 Mb)Path);apply Yat;[discriminate|exact Nl].
- split;[change(w2n YG)with 2701132496 in Min;lia|split;[lia|]];intros j J;destruct(Written j J)as(L&k&K&Bound).
pose proof(f_equal fst Eq)as Memz;change(memory z=memory last)in Memz;rewrite Memz in K;split;[lia|exists k;split;[exact K|lia]].
Qed.
End QaGE.
Module QaGF.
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
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import Q3m.
Lemma YbxT {F}(s:state 64 F)tx records array old new n:w2n old<=w2n new ->YT3 s tx records array old n ->YT3 s tx records array new n.
Proof. intros Le(T&Low&All);split;[exact T|split;[exact Low|intros j J;destruct(All j J)as(R&k&K&Bound);split;[exact R|exists k;split;[exact K|lia]]]]. Qed.
End QaGF.
Module QaGG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qaj Qam Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN Qhz QtJ Qoa Qh7.
Import alignment.
Import Qb9.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QkN QaZ Qaa QU.
Import asm.
Import QeR QwZ Qaj QkN.
Definition YbxU(k:mlstring):=YdB(map strlit["al_addrs";"al_keys";"nkeys";"index"])k.
Definition YbxV {F}(s:state 64 F):=forall k,YbxU k=true ->forall v,FLOOKUP(locals s)k=Some v ->exists x,v=Val x.
Definition YbxW(e:exp 64):=forall F(s:state 64 F)v,YbxV s ->eval s e=Some v ->exists x,v=Val x.
Lemma YbxX k:YbxU k=true ->YbxW(Var Local k).
Proof. intros H F s v All V;exact(All k H v V). Qed.
Lemma YbxY ptr:YbxW(panLang.Load One ptr).
Proof. intros F s v _;cbn[eval is_wf_shape];destruct(eval s ptr)as[[[a]| | ]|];try discriminate;unfold mem_load;cbn[mem_load_f];destruct(classical_dec _);try discriminate;intros[= <-];eauto. Qed.
Lemma YbxZ x y:YbxW(Op Add[x;y]).
Proof. intros F s v _ V;destruct(YBt s x y v V)as(a&b&_&_& ->);exists(panSem.Word(a+b)%w);reflexivity. Qed.
Definition Ybxa(p:prog 64):=forall F(s t:state 64 F)te,mapped s ->Ya s(strlit "te")te ->YbxV s ->w2n te+200<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\ forall a,w2n te+200<=w2n a ->memory t a=memory s a.
Lemma Ybxb off e:off+8<=200 ->YbxW e ->Ybxa(panLang.Store(increment(strlit "te")(n2w off))e).
Proof.
intros L Width F s t te M Te Values Fit Run;split;[exact(proj2(Ybm _ _ _ _ Run))|].
intros a High;destruct(Yuq _ _ _ _ Run)as(v&V);destruct(Width _ _ _ Values V)as(x& ->).
apply(Yac7 _ _ _ _ _ _(Ybg _ _ _ _ Te)V Run);intro Eq;rewrite Eq,Yo in High by lia;lia.
Qed.
Definition Ybxc:=YdB(map strlit["tx_is_blob";"tx_is_setcode"]).
Lemma Ybxd {F}:@read_env F Ybxc.
Proof.
intros f H vs p ls rt L;apply Ym0 in H;destruct H as[<-|[<-|[]]].
- assert(Fn:FLOOKUP Yi(strlit "tx_is_blob")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_blob,One)))by(vm_compute;reflexivity).
pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn L)as Eq;subst p.
exact(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_blob)eq_refl).
- assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn L)as Eq;subst p.
exact(@Ygp F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_setcode)eq_refl).
Qed.
End QaGG.
Module QIm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QPZ.
Import alignment.
Import QcT Qdy Qde Qak Q3b QaX QeE QbH.
Definition Ye1(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(f=strlit "te_new")|_=>false end.
Example env_writers_exclusion:forallb(YaF Ye1 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example env_init_exclusion:forallb(YaF Ye1 YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybxe {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ye1 p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU Ye1 YjX env_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy6 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2o YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel Ye1 env_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Definition Yen:=match find_binding(strlit "te")Yaf with Some b=>b|_=>panLang.Skip end.
Definition Ybxf:=match Yen with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Ybxg:=spine_route(Yfv "al_addrs")Ybxf.
Example environment_to_addresses:unique_route(binding_tail::Ybxg)(Yfv "al_addrs")Yen Yoi/\ spine_check Ybxg(Yfv "al_addrs")(Yfv "al_addrs")Ybxf=true/\slot_route(strlit "te")Ybxg Ybxf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QIm.
Module QP3.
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
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad QpZ Qbb QbL.
Import Parameters.
Import lemmas.
Import QkB Qet Qae Qa9y QpZ QdF Qad.
Local Opaque evaluate Yi.
Theorem Ybxh {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists te,Yn s te/\ret=ValWord te/\Yn t(Yab te(n2w 200)) /\ (w2n te<=w2n Yy ->w2n te+200<=w2n(Yab te(n2w 200))).
Proof.
intros C E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdX st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(YuE _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YM2 in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYE in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSW st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 200))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yab m(n2w 200))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QP3.
Module QaGH.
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
Import QU QhS QaM QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaN Qdz QaD Qhz QtJ Qbo Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Q7V QaP QaZ Qaa QU.
Import asm.
Import QwZ QaD Qdz.
Definition be_address(off:N):exp 64:=Op Add[Var Global(strlit "be");panLang.Const(n2w off)].
Definition Ybxi:=panLang.Store(be_address 32)(panLang.Load One(increment(strlit "hdr")(n2w 24))).
Fixpoint after_beneficiary(p:prog 64):prog 64:=match p with|Seq(panLang.Store(Op Add[Var Global nm;panLang.Const off])_)b=>if(w2n off=?32) &&bool_decide(nm=strlit "be")then b else after_beneficiary b|Seq _ b=>after_beneficiary b|_=>panLang.Skip end.
Definition Ybxj:=after_beneficiary YavH.
Definition Ybxk:=before_mark(YkZ "execute_block")Ybxj.
Lemma Ybxl {F}(s:state 64 F)be off:FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->eval s(be_address off)=Some(ValWord(be+n2w off)%w).
Proof. intro H;cbn[be_address eval extra.OPT_MMAP];rewrite H;change(Some(ValWord(be+(n2w off+n2w 0))%w)=Some(ValWord(be+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition Ybxm(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t(be+n2w 32)%w=memory s(be+n2w 32)%w.
Lemma Ybxn off e:40<=off<120 ->Ybxm(panLang.Store(be_address off)e).
Proof. intros L F s t be M B Fit Run;split;[exact(proj2(Ybm _ _ _ _ Run))|].
apply(Ys6 s t(be_address off)e(be+n2w off)%w(w2n be+40)M(Ybxl s be off B));[rewrite Yo by lia;lia|exact Run|rewrite Yo by lia;lia].
Qed.
Lemma Ybxo p q:Ybxm p ->Ybxm q ->Ybxm(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya2 _ _ _ _ Run)as(u&X&Y);destruct(P F s u be M B Fit X)as(G&W);destruct(Q F u t be(YI _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(Gt&Wt);split;congruence. Qed.
Lemma Ybxp:Ybxm Ybxk.
Proof. repeat first[apply Ybxo|apply Ybxn;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]]. Qed.
Theorem Ybxq {F}(s t:state 64 F)be hdr key:mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->Ya s(strlit "hdr")hdr ->w2n be+120<dimword 64 ->memory s(hdr+n2w 24)%w=panSem.Word key ->evaluate(Seq Ybxi Ybxk,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\memory t(be+n2w 32)%w=panSem.Word key.
Proof.
intros M B H Fit K Run;destruct(Ya2 _ _ _ _ Run)as(u&Put&Rest).
pose proof(proj1(copy_address_value s u _ _ _ _ key(Ybxl _ _ _ B)(Ybg _ _ _ _ H)K Put))as Cell.
pose proof(proj2(Ybm _ _ _ _ Put))as G;assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord be))by(rewrite G;exact B).
destruct(Ybxp F u t be(YI _ _ _ _ Put M)Bu Fit Rest)as(Gt&Keep);split;[rewrite Gt;exact Bu|rewrite Keep;exact Cell].
Qed.
End QaGH.
Module QaGI.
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
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qdy Qhz QtJ QbH Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ.
Import asm.
Import QwZ Qef.
Definition Ybxr(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local dst;panLang.Const off])(Op Add[Var Local src;panLang.Const delta]))_=>bool_decide(dst=strlit "h") &&bool_decide(src=strlit "raw") &&(w2n off=?24)&&(w2n delta=?32)|_=>false end.
Definition Ybxs:=match prefix_target Ybxr[]byte_tail with Some q=>q|_=>panLang.Skip end.
Definition Ybxt:=match Ygo with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybxu:=spine_route Yb9P Ybxt.
Definition Ybxv:=spine_route Ybxr byte_tail.
Definition Ybxw:=YJ9(seq_second::Ybxv)Ybxr.
Example raw_header_route:unique_route(declaration_tail::declaration_tail::Ybxu)Ybxw Ygo(Seq Yb9Q byte_tail) /\ slot_route(strlit "raw")Ybxu Ybxt=true/\ unique_route(seq_second::Ybxv)Ybxr(Seq Yb9Q byte_tail)Ybxs/\ slot_route(strlit "raw")Ybxv byte_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaGI.
