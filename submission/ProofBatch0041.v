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
Module QYK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbz QN QJ Qaf QaJ Qvn QlT QYq QcP QvB Qdj Qav Qke QiY.
Open Scope N_scope.
Definition YbqD(p:prog 64):=match p with|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"]) |_=>false end.
Example depth_observer_excluded:forallb(YaG YbqD YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:Yq2 Ya0.
Proof. intros k[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=Yi.
Hypothesis Prior:YbqB en cap lower.
Lemma YbqE x:reached Ya0 en(fst x)(snd x) ->Yq2(fst x) ->YZw(Yek cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLC YJy(Yek cap)_ lower p s(YJ _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply YbqA;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YbLP p s q u Edge(YJ _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YN0 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(YbqC en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma YbqF p s q u:reached Ya0 en p s ->Yq2 p ->child_run p s q u ->YZw(Yek cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YbLP p s q u Edge(YJ _ _ Code _ _ Site)Safe)as[Child|W].
- exact(YbqE(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(YbqC en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma YbqG p s q u:reached Ya0 en p s ->Yq2 p ->Yek cap(globals s) ->child_run p s q u ->lower<=clock u ->Yek cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(YbqF _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbqF _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbqF _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbqF _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YbqH:Yek cap(globals en) ->forall p s,reached Ya0 en p s ->YbqD p=true ->lower<=clock s ->Yek cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(Yq2 p/\(lower<=clock s ->Yek cap(globals s))) \/excludes_site YbqD YmP p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|intro L;apply(YbqG _ _ _ _ Path Safe(Range ltac:(pose proof(YBs _ _ _ _ H);lia))H L)].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeL YbqD YmP depth_observer_excluded _ _ _ _ _ _ C Enter(YbLR f In)).
+right;exact(YBS YbqD YmP depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_&V)|X];[exact(V Low)|].
pose proof(YaS _ _ depth_observer_excluded p s p s(YJ _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Within.
Theorem YbqI {F}(en s:state 64 F)cap p:code en=Yi ->Yek cap(globals en) ->reached Ya0 en p s ->YbqD p=true ->Yek cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YbqH en cap(clock s)C _ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(Yay _ _ _ _ Visit);lia.
Qed.
End QYK.
Module QaEw.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaN Qas Qva Qav Qke Qaq Qvn QlT QiY QBE Qsu QvB Qy8 QaJ.
Import Qaf FrameIterationWork Qa5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbz ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QaJ Qvn Qaq Qqq Qa97 Qas QvB QlT Qke QiY Qav.
Local Opaque Yi guestAst evaluate.
Import Qy8 Qof.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbLT root start lower.
Lemma YbqJ p s q u:reached root start p s ->YbLM p s q u ->YZw YbLK(lower-1)q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t E Ok Low Arena.
pose proof(YJ _ _ Code _ _ Site)as C;destruct Enter as(vs&A&L&Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold YbLN in X;rewrite D in X.
pose proof(Yb2J _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YbLE f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YQC _ _ _ _ Site)Base)Arena(Release p s f args body ls sh Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem YbqK x:reached root start(fst x)(snd x) ->Yq2(fst x) ->YZw YbLK(lower-1)(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YJ _ _ Code _ _ Site)as C.
apply(YbLC YJy YbLK YbLL(lower-1)p s C Normal).
intros q u Edge;destruct(YbLP p s q u Edge C Normal)as[Safe|W].
- exact(IH(q,u)(YN0 _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YbqJ _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLT root start lower.
Let Valid p(s:state 64 F):=Yq2 p/\(lower-1<=clock s ->Y7 s).
Let Closed p:=excludes_site heap_observer YmP p=true.
Lemma YbqL p s q u:reached root start p s ->Yq2 p ->child_run p s q u ->YZw YbLK(lower-1)q u.
Proof.
intros Site Pure Edge;destruct(YbLP p s q u Edge(YJ _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YbqK root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YbqJ root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma YbqM p s q u:reached root start p s ->Valid p s ->child_run p s q u -> (lower-1<=clock u ->Y7 u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YBs _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YbqL _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbqL _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbqL _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbqL _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaG observer YmP)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbLT root start lower.
Let Valid p(s:state 64 F):=Yq2 p/\(lower-1<=clock s ->Y7 s).
Let Closed p:=excludes_site observer YmP p=true.
Theorem YbqN:Y7 start ->Yq2 root ->forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->Y7 s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqM root start lower Code Base Releases _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(YeL observer YmP Excluded _ _ _ _ _ _ C Enter(YbLR f W)).
+right;exact(YBS observer YmP Excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaS observer YmP Excluded p s p s(YJ _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Observed.
Local Opaque guestAst Yi evaluate.
End QaEw.
Module QaEx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QN QYK QYq QaEv QaEw Qy8 QgF QJ Qaq Qaf QaJ QG QQ Qas Qdj QAP Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YbqO {F}(start en s:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ya0 en ->Y7 en ->reached Ya0 en p s ->YbqD p=true ->Y7 s.
Proof.
intros M B Root Init At Seen;pose proof(YJ _ _(proj1 M)_ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YbqN YbqD depth_observer_excluded Ya0 en(clock s+1)C(eq_trans(YQC _ _ _ _ Root)B)_ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(Ywd start M B q u args b ls sh w(reached_trans _ _ _ _ _ _ Root Visit)_(N.le_0_l _)Enter Word);destruct q;exact Here.
- split;intros ->.
+destruct no_frame_reset as(Table&H);pose proof(YaS _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+pose proof(Ybq8 en u q args C Visit Here)as ->.
refine(YbLo Ya0 en u q b ls sh w hp fp sp C(proj2(proj2 depth_release_check))Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st)_ st _ Mark eq_refl eq_refl).
pose proof(Yay _ _ _ _ Mark);lia.
Qed.
End QaEx.
Module Qkk.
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
Import QyQ.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaI.
Import SourceSemantics.
Import QbD Qaq QhK Qac Qdu Qao.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QZE QaEo QWs QYK QcP Qas QaAL Qa5s QlN.
Definition YgA {F}(en:state 64 F)(addr:word 64):=forall p s,reached YaL en p s ->YbqD p=true ->Yek(w2n addr)(globals s) /\ Y7 s.
Lemma YbqP p f args:YN p f args ->(f=strlit "compute_jumpdests" \/f=strlit "decode_account_from_leaf") ->YbqD p=true.
Proof. intros Here N;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];destruct N as[->| ->];reflexivity. Qed.
Lemma YbqQ {F}(en:state 64 F)addr initial:mapped en ->YgA en addr ->forall site args,YN site(strlit "compute_jumpdests")args ->YcQ YaL en(Ynj addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
exfalso;exact(YnQ 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t x(proj1 M)Run). }
destruct(YbUx s t args b ls rt v M Enter Run)as(len& -> &Len&Fit).
destruct(Ord _ _ At(YbqP _ _ _ Here(or_introl eq_refl)))as[(fp&sp&Fp&Sp&Range)_].
destruct(Y2Y(set_locals ls(dec_clock s))t len fp sp v(proj1 M)Len Fit Fp Sp(proj1 Range)Run)as(bm&_&_&Ext&_&Keep).
unfold Ynj in*;rewrite Keep;[exact Prior|right;lia].
Qed.
End Qkk.
Module QaEy.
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
Import QdP QT.
Open Scope N_scope.
Import Qa6D QJ Qap Qkw Qbe.
Definition row_cost parts price cap:=YF(YAf parts)+(YF(YAf parts)+price)*cap.
Definition YbqR:=Ydr YtB.
Lemma YbqS {F} root(start:state 64 F):Yik root start YtB.
Proof. intros f ps p sh n D P;apply YdP;exact(Yau7 _ _ _ _ _ D P). Qed.
End QaEy.
Module Qzx.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7.
Definition YbqT:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End Qzx.
Module Qzk.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qbe QT QN.
Open Scope N_scope.
Import panSem.
Import QT6 Q8f QJ.
Definition YbqU(builder merge:N)f:=if decide(f=strlit "update_builder_from_tx")then Some builder else if decide(f=strlit "merge_tx_into_block")then Some merge else None.
Definition YbqV a b:=Ydr(YbqU a b) (Yh guestFn_incorporate_tx_into_block).
Definition YbqW:=6+builder_work+Yatu.
Example checked_incorporation_quote:YbqV builder_work Yatu=Some YbqW.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi builder_work Yatu.
End Qzk.
Module QUj.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbY QT QN.
Open Scope N_scope.
Import Ast.
Import Qv2.
Local Opaque Yi.
Import QbX QJ QaR.
Lemma YbqX {F} root(start s u:state 64 F):reached root start Yen s ->Yan tx_guard s=true ->evaluate(YdM,dec_clock s)=(None,u) ->reached root start YdM(dec_clock s) /\ reached root start Yen u.
Proof.
intros R G B;unfold Yan in G;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in G as[W C];apply Bool.negb_true_iff in W,C.
assert(NZ:w<>n2w 0)by(intro Z;assert(K:bool_decide(w=n2w 0)=true)by(apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End QUj.
Module QaEz.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7 Q51 Q5J Q6o QSX.
Definition YbqY:N:=10^84.
Import QaR.
Definition YbqZ:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.
Local Opaque YbqZ Yatx YbqY YatY YatU Y1l.
End QaEz.
Module Qnp.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX QZd QW6 Qoa.
Definition Ybqa:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition Ybqb:N:=10^83.
Definition Ybqc(driver:N):=Yaux|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",Ybqa) |+ (strlit "run_frames",driver).
Definition Ybqd:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition Ybqe driver:=fold_left YQ2 Ybqd(Ybqc driver).
Import alignment.
Example startup_budget_checked:entry_quote Yarg=Some Ybqa.
Proof. vm_compute;reflexivity. Qed.
Definition Ybqf:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.
Local Opaque Yaux Ybqa Ybqb Yi Yh.
End Qnp.
Module Qzt.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QjX QSX QZd.
Import Qnp FrameIterationWork Qa5 Qqm Qa50.
Definition Ybqg:=List.map strlit[
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].
Definition Ybqh:=89571714699644032633136825656356630775826095516828596769357053642407980.
Local Opaque Yaux Ybqa Yi Yh YasH Yaa9.
End Qzt.
Module QaF0.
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
Import QJ Qf1 Qdf QmA.
Definition Ybqi p ticks cap:=(4+Ym9 p ticks)*cap.
Definition Ybqj:=635392250123051364570218746521627260942264.
Definition Ybqk:=1759453929110314608297175695559076690031691968793.
Local Opaque Yb0P Ym9 Yi evaluate.
Definition Ybql:=4621034552770935630870110555890394588754577.
Definition Ybqm:=1759453929110314609384625226431293441707975661135.
End QaF0.
Module QaF1.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 Qje QjX Q51 Qzx Qnp.
Import HostMemory.
Import FrameIterationWork.
Section Prices.
Variables Ybqf Ybqn:N.
Definition Ybqo:=Yarz Ybqf Yatx YbqT YasM.
Local Opaque YbqT Yi.
End Prices.
End QaF1.
Module Qn7.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QjX QSX QbQ QZd Qoa.
Import Qnp FrameIterationWork Qa5 Qqm Qbe.
Import Qzt Qv2 Qa50.
Definition Ybqp decoder:=(Yaux|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",Ybqa)) |+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+Yaa9(2^64)).
Definition Ybqq decoder:=fold_left YQ2 Ybqg(Ybqp decoder).
Definition Ybqr decoder:=Ydr(YaN(Ybqq decoder))YR.
Definition Ybqs:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:Ybqr YafH=Some Ybqs.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yaux Ybqa Yi Yh YasH Yaa9.
End Qn7.
Module QaF2.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT Qb5 Qa39.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qkj Qap Qlv QAS QsX QrZ Qpt.
Local Opaque Yi evaluate.
Lemma Ybqt:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybqu input(s t:state 64 HostMemory):mapped s ->Yacb input s ->evaluate(YgX,s)<>(None,t).
Proof.
intros M Big E;unfold YgX in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite Ybqt in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
eapply(Yacr input(set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_&&_)%bool;[|discriminate].
eapply(Y9E Ya1a);[reflexivity|exact E].
Qed.
Definition Ybqv:=1+(YF YgX+(Yaco+YaiA)+0).
Lemma Ybqw input(s:state 64 HostMemory)tail:mapped s ->Yacb input s ->Ybr s(Seq YgX tail)Ybqv.
Proof.
intros M Big;apply YrZ.
- apply YaKj;[exact M| |exact YaiB].
intros ps p ret ls Fn;rewrite Ybqt in Fn;injection Fn as _<- _.
exact(Yacp input(set_locals ls(dec_clock s))M Big).
- intros mid E;exact(False_rect _(Ybqu input s mid M Big E)).
Qed.
End QaF2.
Module QaF3.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ QhC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Ybqx {F} (initial:ffi.ffi_state F)p:=forall(s t:state 64 F)r,mapped s ->panSem.ffi s=initial ->evaluate(p,s)=(r,t) ->successful r ->panSem.ffi t=initial.
Definition Ybqy {F} (initial:ffi.ffi_state F)f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 F)v,mapped s ->panSem.ffi s=initial ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->panSem.ffi t=initial.
Definition Ybqz {F} initial allow:=forall f,allow f=true -> @Ybqy F initial f.
Import finite_map.
Import string.
Definition inert_primitive(p:prog 64) :=match p with|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>host_check allow a&&host_check allow b|Dec _ _ _ b|While _ b=>host_check allow b|DecCall _ _ f _ b=>allow f&&host_check allow b|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f|panLang.Call(Some(Some(k,key),None))f _=>allow f|_=>inert_primitive p end.
Lemma Ybr0 {F} initial p:inert_primitive p=true -> @Ybqx F initial p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat first[solve[injection E as<- <-;exact A]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
all:injection E as<- <-;destruct v;exact A.
Qed.
Lemma Ybr1 {F} initial g b: @Ybqx F initial b -> @Ybqx F initial(While g b).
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
Lemma Ybr2 {F} initial allow: @Ybqz F initial allow ->forall p,host_check allow p=true -> @Ybqx F initial p.
Proof.
intros Env p;induction p;cbn[host_check];try apply Ybr0;try apply IHp;try(intros Check;apply Ybr1,IHp,Check).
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
Definition Ybr3(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if host_check allow p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma Ybr4 {F} initial allow f: @Ybqz F initial allow -> @Ybqz F initial(Ybr3 allow f).
Proof.
intros Env;unfold Ybr3;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(host_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Ybr2 initial allow Env body Check st t _ M A Run I)end.
Qed.
End QaF3.
Module QaF4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaF3 Qbq Qom Qei Qkj QT.
Open Scope N_scope.
Definition Ybr5:=fold_left Ybr3 YaiE(fun f=>bool_decide(f=strlit "trap_with")).
Lemma Ybr6 {F} initial:@Ybqz F initial Ybr5.
Proof.
apply(Ypf Ybr3(@Ybqz F initial) (Ybr4 initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite YOK in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exfalso;exact(YQX _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel(p:prog 64):=match fuel,p with|S n,Seq a b=>host_check Ybr5 a&&prefix_host_check n b|_,_=>true end.
Example startup_host_checked:prefix_host_check 14(Yh guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check Ybr5 Ya1m=true.
Proof. vm_compute;reflexivity. Qed.
End QaF4.
Module QaF5.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT Qb5 QfZ Qa39.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qei Qkj Qap Qpt.
Local Opaque Yi evaluate.
Import QaF2 QaF4 QaF3 Qei Qbe QbQ QhC QQ QaY Qmz Qq5 QkX QfZ Qax Qej.
Lemma Ybr7 input(s t:state 64 HostMemory):Yacb input s ->panSem.ffi t=panSem.ffi s ->sh_memaddrs t=sh_memaddrs s ->Yacb input t.
Proof. intros(O&H&D&B)E S;unfold Yacb;rewrite E,S;auto. Qed.
Definition Ybr8 input p n:=forall s,mapped s ->Yacb input s ->Ybr s p n.
Lemma Ybr9 input fuel p tail a b:prefix_host_check fuel p=true ->fine_prefix fuel(YaN YaiF)p=(Some a,tail) ->Ybr8 input tail b ->Ybr8 input p(a+b).
Proof.
revert p tail a b;induction fuel as[|n IH];intros p tail a b Safe Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[prefix_host_check]in Safe;apply Bool.andb_true_iff in Safe as[Left Rest].
cbn[fine_prefix]in Q;destruct(fine_prefix n(YaN YaiF)p2)as[[v|]q]eqn:T;destruct(Ydr(YaN YaiF)p1)as[w|]eqn:V;try discriminate Q;injection Q as<- <-.
change(Ybr8 input(Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b)with(1+(w+(v+b)))by lia.
intros s M Big;apply YrZ.
+intros r t k;exact(YeF _ YaiG _ _ V s r t k M).
+intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(IH _ _ _ _ Rest T Right u(YI _ _ _ _ E M)).
apply(Ybr7 _ s u Big);[exact(Ybr2 _ _(Ybr6(panSem.ffi s))p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma YbrA input key args tail n:Ybr8 input tail n ->Ybr8 input(DecCall key One(strlit "alloc")args tail) (YF(DecCall key One(strlit "alloc")args tail)+(84+n)).
Proof.
intros Tail s M H;apply YaKq with(post:=Yacb input);[exact M| |].
- intros ps p ret ls D;rewrite Yex in D;injection D as<- <- <-;split.
+intros r t k;exact(YeF _ YaaT(Yh guestFn_alloc)84 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(Ybr7 input s u H);[exact(YaMx(set_locals ls(dec_clock s))u v(proj1 M)E)|exact Sh].
- intros u ls Mu Hu;exact(Tail(set_locals ls u)Mu Hu).
Qed.
Lemma YbrB input key tail n:Ybr8 input tail n ->Ybr8 input(Dec key One(panLang.Const(words.n2w 0))tail) (2+n).
Proof. intros Tail s M H r t k E G W;refine(YpU _ _ _ _ _ _ _ _ _ _ E G W);intros v _ u o j;exact(Tail(set_var key v s)M H o u j). Qed.
Lemma YbrC input:Ybr8 input(Yh guestFn_main) (YaiJ+1845).
Proof.
apply(Ybr9 input 14 _ _ _ _ startup_host_checked checked_startup_prefix).
change(Ybr8 input Ya1n(2+(84+(2+(84+(1+(299+(2+(2+Ybqv))))))))).
unfold Ya1n;apply YbrA,YbrA.
intros s M Big;apply(YrZ _ _ _ 299(2+(2+Ybqv))).
- exact(YaXG s(local_arg "z32") (panLang.Const(words.n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
pose proof(Ybr7 input s u Big(Ybr2 _ _(Ybr6(panSem.ffi s))_ clear_host_checked s u None M eq_refl E I)Sh)as Hu.
exact(YbrB input _ _ _(YbrB input _ _ _(fun st Map B=>Ybqw input st Yom Map B))u(YI _ _ _ _ E M)Hu).
Qed.
End QaF5.
Module QvI.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT Qb5 QfZ Qa39.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import Qei Qap QtD.
Local Opaque Yi evaluate.
Import Qei QhC QQ QfZ QaF5 Qpq QG Qky QbY QaA Qah.
Definition YbrD:=1+(YaiJ+1845).
Lemma YbrE {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->panSem.ffi t=panSem.ffi s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Import list.
Local Opaque Yp4 guestAst YaiJ.
Lemma YbrF input(s:state 64 HostMemory):mapped s ->Yacb input s ->Qb5.Ybr s QG.entry_call YbrD.
Proof.
intros M Big r t k E Good W;unfold QG.entry_call in E,W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),entry_declaration in E,W.
cbn[LENGTH MAP ZIP List.map]in E,W.
lazymatch type of W with context[if ?test then Some(Yp4,_)else None]=>destruct test eqn:Valid end;[|injection W as<-;change(1<=1+(YaiJ+1845));lia].
destruct(clock s=?0);[injection W as<-;change(1<=1+(YaiJ+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yp4,?st)]=>set(callee:=st)in*end.
destruct(evaluate(Yp4,callee))as[res u]eqn:Run.
destruct(YaD YF Yp4 callee)as[j J];rewrite J in W.
assert(NT:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(YbrC input callee M Big res u j Run NT J)as B.
destruct res as[exit|];[destruct exit|];injection W as<-;change(1+(j+0)<=1+(YaiJ+1845));lia.
Qed.
Theorem YbrG input out:1073741808<YAE input ->YajL input out YbrD.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(YbrE _ _ _ D)as Ffi.
assert(H:Yacb input(set_clock k s0)).
{ unfold Yacb;change(panSem.ffi(set_clock k s0))with(panSem.ffi s0);rewrite Ffi;repeat split;[exact(Yall _ _ _ D)|exact Big]. }
exact(YbrF input _ M H res t j E ltac:(intros ->;exact O)W).
Qed.
End QvI.
Module QaF6.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX.
Definition YbrH:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*YbrH.
End QaF6.
Module QaF7.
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
Import QU QdP QT QmU QaB QaZ.
Open Scope N_scope.
Import Qa6D.
Section MergeCursors.
Variables(i j:mlstring).
Definition YbrI {F} (s:state 64 F)a b:=Ya s i a/\ Ya s j b.
Definition YbrJ {F} p:=forall(s t:state 64 F)a b,YbrI s a b ->evaluate(p,s)=(None,t) ->YbrI t(a+n2w 1)%w b \/YbrI t a(b+n2w 1)%w.
Lemma YbrK {F} p x y(s t:state 64 F)a b:framed_stride i p=Some x ->framed_stride j p=Some y ->YbrI s a b ->evaluate(p,s)=(None,t) ->YbrI t(a+n2w x)%w(b+n2w y)%w.
Proof.
intros X Y(A&B)E;pose proof(Yas1 i p x X s a A)as I;pose proof(Yas1 j p y Y s b B)as J;rewrite E in I,J;split;assumption.
Qed.
Lemma YbrL {F} p:(framed_stride i p=Some 1/\ framed_stride j p=Some 0) \/ (framed_stride i p=Some 0/\ framed_stride j p=Some 1) ->@YbrJ F p.
Proof.
intros[(X&Y)|(X&Y)]s t a b Slots E;pose proof(YbrK p _ _ s t a b X Y Slots E)as D;rewrite(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma YbrM {F} g p q:@YbrJ F p ->@YbrJ F q ->@YbrJ F(If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YbrN {F} p q:@YbrJ F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 -> @YbrJ F(Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(Ya1 _ _ _ _ E)as(u&Head&Tail).
destruct(P _ _ _ _ Slots Head)as[Step|Step];pose proof(YbrK q 0 0 u t _ _ X Y Step Tail)as D;rewrite !(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma YbrO {F} (s t:state 64 F)k v a b:k<>i ->k<>j ->YbrI s a b ->YbrI(set_var k v(set_locals(locals s)t))a b.
Proof.
intros I J(A&B);unfold YbrI,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma YbrP {F} (s t:state 64 F)k a b:k<>i ->k<>j ->YbrI t a b ->YbrI(YcU s t k)a b.
Proof. intros I J(A&B);split;apply Ycw;assumption. Qed.
Lemma YbrQ {F} k sh e p:k<>i ->k<>j ->@YbrJ F p ->@YbrJ F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(YdV _ _ _ _ _ _ E)as(v&u&V&Tail& ->).
assert(Inside:YbrI(set_var k v s)a b)by exact(YbrO s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply YbrP;assumption.
Qed.
Lemma YbrR {F} k sh fn args p:k<>i ->k<>j ->@YbrJ F p ->@YbrJ F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&_&_&_&Tail& ->).
destruct(P _ _ _ _(YbrO s z k val a b I J Slots)Tail);[left|right];apply YbrP;assumption.
Qed.
End MergeCursors.
Theorem YbrS {F}:@YbrJ(strlit "i")(strlit "j")F(snd Y3K).
Proof.
do 2(apply YbrQ;[discriminate|discriminate|]).
apply YbrR;[discriminate|discriminate|].
apply YbrN;[|reflexivity|reflexivity].
apply YbrM;apply YbrL;[left|right];split;reflexivity.
Qed.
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
Import QdP QT.
Open Scope N_scope.
Import Qa6D QcZ QaF7 Qko QaEy Qbu QJ QQ Qap QaR.
Definition YbrT a b:exp 64:=Cmp Less(Var Local(strlit a))(Var Local(strlit b)).
Definition YbrU(e:exp 64):=Cmp NotEqual(Const(n2w 0))e.
Definition YbrV(p q:exp 64):=Op And[YbrU p;YbrU q].
Lemma YbrW {F} (s:state 64 F)p q w:eval s(YbrV p q)=Some(ValWord w) ->w<>n2w 0 ->exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0/\ b<>n2w 0.
Proof.
cbn[YbrV YbrU eval extra.OPT_MMAP].
destruct(eval s p)as[[[a]| | ]|]eqn:P;try discriminate.
destruct(eval s q)as[[[b]| | ]|]eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=b))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as<-;reflexivity.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=a))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as<-;reflexivity.
Qed.
Definition YbrX {F} (s:state 64 F):=Yu0 Ye6 s(strlit "i")+Yu0 Ye6 s(strlit "j").
Definition YbrY:=2*(dimword 64-1).
Lemma YbrZ {F} (s:state 64 F)w:eval s(fst Y3K)=Some(ValWord w) ->w<>n2w 0 ->exists a b,YbrI(strlit "i")(strlit "j")s a b/\ Ye6 a<dimword 64-1/\ Ye6 b<dimword 64-1.
Proof.
intros G Nz;destruct(YbrW s(YbrT "i" "mid")(YbrT "j" "right")w G Nz)as(x&y&X&Y&Nx&Ny).
destruct(Ya0S _ _ _ _ X Nx)as(a&A&I).
destruct(Ya0S _ _ _ _ Y Ny)as(b&B&J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.
Lemma Ybra {F} (s:state 64 F)a b:YbrI(strlit "i")(strlit "j")s a b ->YbrX s=Ye6 a+Ye6 b.
Proof.
intros(A&B);unfold YbrX;rewrite(Yw3 _ _ _ _ A),(Yw3 _ _ _ _ B);reflexivity.
Qed.
Theorem Ybrb {F} root(start:state 64 F)price:Yb0 root start(snd Y3K)price ->Yb0 root start(YAf Y3K) (row_cost Y3K price YbrY).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>YbrY-YbrX st).
eapply N.le_trans with(m:=row_cost Y3K price(rank s));[|unfold row_cost,rank;nia].
eapply(YnU YF(fst Y3K)(snd Y3K) (fun st n=>reached root start(YAf Y3K)st/\ mapped st/\ n=rank st)price); [|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u(Here&Map& ->)G NZ Fuel B Nt.
destruct(YbrZ st v G NZ)as(a&b&Slots&I&J).
assert(Room:YbrX st<YbrY)by(rewrite(Ybra _ _ _ Slots);unfold YbrY;lia).
split.
- intros h H;refine(Cost(dec_clock st)res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(YEU(snd Y3K)eq_refl _ _ B)].
pose proof(YbrS(dec_clock st)u a b Slots B)as Step.
assert(Grow:YbrX u=YbrX st+1).
{ rewrite(Ybra _ _ _ Slots);destruct Step as[Step|Step];rewrite(Ybra _ _ _ Step).
- rewrite(YQT a 1(dimword 64-1)I ltac:(vm_compute;reflexivity));lia.
- rewrite(YQT b 1(dimword 64-1)J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(YI _ _ _ _ B Map)eq_refl).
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
Import QdP QT Qmu.
Open Scope N_scope.
Import Qa6D QVC QaF7 QaEy Qbu QJ Qap QaR QaF8 Qkw Qbe Qmu.
Definition Ybrc g p:=match YbqR p with|Some k=>match g with Cmp Less _ _=>Yas2 g p k|_=>Some((YF(While g p)+k)*YbrY)end|None=>None end.
Definition Ybrd:=normal_quote_using Ybrc YtB(snd YPs).
Lemma leaf_budget {F} root(start:state 64 F)p n:YbqR p=Some n ->Yb0 root start p n.
Proof. intro C;exact(YND root start _ _(YbqS _ _)p n(YSo _)C). Qed.
Local Opaque YtB YbqR.
Lemma Ybre {F} root(start:state 64 F)parts: (parts=Yb03 \/parts=Yb04) ->forall e,Ybrc(fst parts)(snd parts)=Some e ->Yb0 root start(YAf parts)(YF(YAf parts)+e).
Proof.
intros[Ei|Ej]e Q;subst parts;unfold Ybrc in Q;destruct(YbqR _)as[n|]eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with YbqR(snd ?parts)=Some ?num=>eapply(Yas5(reached root start) (fst parts)(snd parts)num e)end;[intros;eapply reached_child;eassumption|exact Q|];exact(leaf_budget root start _ _ C).
Qed.
Lemma Ybrf {F} root(start:state 64 F):forall e,Ybrc(fst Y3K)(snd Y3K)=Some e ->Yb0 root start(YAf Y3K)(YF(YAf Y3K)+e).
Proof.
intros e Q;unfold Ybrc in Q;destruct(YbqR(snd Y3K))as[n|]eqn:C;[|discriminate].
change(Some((YF(YAf Y3K)+n)*YbrY)=Some e)in Q;injection Q as<-.
apply Ybrb;exact(leaf_budget root start _ _ C).
Qed.
Theorem Ybrg {F} n:Ybrd=Some n -> @Yb9 F YF(snd YPs)n.
Proof.
intros Q s r t k M;refine(YVI(snd YPs)s _ _(YbqS _ _)_ _ _ Q _ r t k(reached_root _ _)M).
cbn[snd YPs Yb02 Yty outer_loops List.nth Yh guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(Ybrf(snd YPs)s).
- exact(Ybre(snd YPs)s Yb03(or_introl eq_refl)).
- exact(Ybre(snd YPs)s Yb04(or_intror eq_refl)).
Qed.
Definition Ybrh:=21778071765242379273892757087213689503233.
Example merge_pass_checked:Ybrd=Some Ybrh.
Proof. vm_compute;reflexivity. Qed.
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
Import QU QdP QT.
Open Scope N_scope.
Import QaF7 QJ QaR.
Lemma Ybri {F} (s:state 64 F)k1 k2(x y v:word 64):Ya s k1 x ->Ya s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->eval s(Cmp Less(Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn[eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec(INT_MIN 64)(w2n x));[lia|];destruct(N.leb_spec(INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec(Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as<-;contradiction.
Qed.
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
Import QdP QT.
Open Scope N_scope.
Import QaF7 QaEy QJ QaR Qa6D QbY.
Definition Ybrj:=match YbqR Yb07 with Some cost=>cost|None=>0 end.
Example swap_checked:YbqR Yb07=Some Ybrj.
Proof. vm_compute;reflexivity. Qed.
End QaFB.
Module Qzl.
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
Import QU QdP QT QaO.
Open Scope N_scope.
Import QaF7 QaEy QJ QQ Qap QaA QaR Qa6D QaF9 Qmz Qb5 Qpt QbY.
Definition Ybrk:=Yh guestFn_sort_elems.
Definition Ybrl:=match Ybrk with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q))))))=>q|_=>Skip end.
Definition Ybrm:=Seq(YAf Yty)Ybrl.
Definition Ybrn {F} p cost:=forall(s:state 64 F)n,mapped s ->Ya s(strlit "n")n ->w2n n<=4294967296 ->Ybr s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@Ybrn F p price -> @Ybrn F(Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P(set_var key v s)n M);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.
Definition Ybro:=match Ybrk with Seq a _=>a|_=>Skip end.
Definition Ybrp(o:option N):=match o with Some n=>n|None=>0 end.
Lemma Ybrq:YbqR Ybro=Some(Ybrp(YbqR Ybro)).
Proof. vm_compute;reflexivity. Qed.
Lemma input_prefix {F} a b k rest:YbqR a=Some k ->framed(strlit "n")a=true -> @Ybrn F b rest ->@Ybrn F(Seq a b)(1+(k+rest)).
Proof.
intros Quote Frame Tail s n M Nn Size;apply YrZ.
- intros r t h;exact(leaf_budget a s a k Quote s r t h(reached_root _ _)M).
- intros u Run;apply(Tail u n(YI a s u None Run M));[exact(kept_word _ _ _ _ _ Frame Run Nn)|exact Size].
Qed.
End Qzl.
Module Qml.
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
Import QT QN QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QuM Qp5 Qjf Qe7 QVC QJ QCJ.
Definition Ybrr u d w:=Yas3(YasC u d w)3(Yh guestFn_compute_state_root).
Lemma Ybrs {F} root(start:state 64 F)u d w n:Yb0 root start(Yh guestFn_mpt_set)u ->Yb0 root start(Yh guestFn_mpt_root)d ->Yb0 root start(Yh guestFn_mpt_from_witness)w ->Ybrr u d w=Some n ->Yb0 root start(Yh guestFn_compute_state_root)n.
Proof.
intros U D W Q;refine(Yas6 root start(YasC u d w)3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold YasC;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
{ apply bool_decide_spec in S;subst;intros[= <-];Yao0 Decl "mpt_set" guestFn_mpt_set[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)]One U. }
destruct(bool_decide(f=strlit "mpt_root"))eqn:T.
{ apply bool_decide_spec in T;subst;intros[= <-];Yao0 Decl "mpt_root" guestFn_mpt_root[(strlit "m",One);(strlit "out",One)]One D. }
destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:E.
{ apply bool_decide_spec in E;subst;intros[= <-];Yao0 Decl "mpt_from_witness" guestFn_mpt_from_witness[(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)]One W. }
intros V;apply YdP;exact(YasF _ _ _ _ _ Decl V).
Qed.
Definition Ybrt:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End Qml.
Module Qlo.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 Qgl Qkw Q5J Q6o QSX QVC Qak.
Definition Ybru msg incorporation f:=if bool_decide(f=strlit "process_message_call")then Some msg else if bool_decide(f=strlit "incorporate_tx_into_block")then Some incorporation else YatY YatU Y1l f.
Definition Y8S msg inc:=Yas3(Ybru msg inc)2 Yag.
Local Opaque Yi Yih Yag YatY YatU Y1l Yh Yas3.
Theorem Ybrv {F} root(start:state 64 F)msg inc price:Y8S msg inc=Some price ->Yb0 root start(Yh guestFn_process_message_call)msg ->Yb0 root start Yih inc ->Yb0 root start Yag price.
Proof.
intros Q Msg Build;apply(Yas6 root start(Ybru msg inc)2);[|exact Q].
assert(Helpers:Yik root start(YatY YatU Y1l)).
{ intros f ps p sh n D P;apply YdP;exact(Yatc _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else YatY YatU Y1l f).
assert(Merge:Yik root start merge_calls).
{ unfold merge_calls;refine(Yau8 root start _(strlit "incorporate_tx_into_block") []Yih One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Build. }
change(Yik root start(fun f=>if bool_decide(f=strlit "process_message_call")then Some msg else merge_calls f)).
refine(Yau8 root start _(strlit "process_message_call") [(strlit "msg",One)] (Yh guestFn_process_message_call)One _ Merge _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Msg.
Qed.
End Qlo.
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
Import QU QdP QT Qdc.
Open Scope N_scope.
Import Qa6D Qdc.
Definition normal_finish {F} p(s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma Ybrw {F} key e body(s:state 64 F)w:eval s e=Some(ValWord w) ->normal_finish body(set_var key(ValWord w)s) ->normal_finish(Dec key One e body)s.
Proof.
intros V(u&B);unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
match goal with|-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A(u&B);exists u;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma Ybrx {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma Ybry {F} key(s:state 64 F)n:Ya s(strlit "n")n ->Ya s key(n2w 0) ->evaluate(Yb0A key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn[Yb0A evaluate_body eval loc];rewrite Nn,Zero;cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma Ybrz {F} k e(s:state 64 F)old w:Ya s k old ->eval s e=Some(ValWord w) ->normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with|-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold Ya in*;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first[assumption|reflexivity].
Lemma Ybs0 {F} (s:state 64 F)i j:Ya s i(n2w 0) ->Ya s j(n2w 0) ->eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma Ybs1 {F} (s:state 64 F):Ya s(strlit "i")(n2w 0) ->Ya s(strlit "mid")(n2w 0) ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "right")(n2w 0) ->eval s(fst Y3K)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst Y3K)with(Op And[Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn[eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma Ybs2 {F} (s:state 64 F)n:Ya s(strlit "n")n ->Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->normal_finish(snd YPs)s.
Proof.
intros Nn Left Width;rewrite Yb0F;unfold Yb0B.
Ltac Ybs3:=apply(Ybrw _ _ _ _(n2w 0));[cbn[eval extra.OPT_MMAP];unfold Ya in*;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_|- _=>rewrite H end;reflexivity|].
Ybs3;apply skip_prefix;[eapply(Ybry _ _ n);[zero_slot|zero_slot]|].
Ybs3;apply skip_prefix;[eapply(Ybry _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with|-normal_finish _ ?st=>change(normal_finish(Dec(strlit "i")One(loc "left")(Dec(strlit "j")One(loc "mid")(Dec(strlit "k")One(loc "left") (Seq(YAf Y3K)(Seq(YAf Yb03)(Seq(YAf Yb04)Yb0G))))))st)end.
do 3(apply(Ybrw _ _ _ _(n2w 0));[cbn[eval loc];zero_slot|]).
apply skip_prefix;[apply Ybrx;apply Ybs1;zero_slot|].
do 2(apply skip_prefix;[apply Ybrx;apply Ybs0;zero_slot|]).
apply(Ybrz _ _ _(n2w 0)(n2w 0));[zero_slot|cbn[eval loc];zero_slot].
Qed.
End QaFC.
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
Import QU QdP QT Qdc.
Open Scope N_scope.
Import Qa6D Qdc QaFC.
Lemma Ybs4 n:clipped n(n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma Ybs5 {F} (s:state 64 F)n:Ya s(strlit "left")(n2w 0) ->Ya s(strlit "n")n ->eval s(fst YPs)=Some(ValWord(if(n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst YPs)with(Cmp Less(loc "left")(loc "n"));cbn[eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem Ybs6 {F} (s:state 64 F)n r t:Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n -> (n2w 0<n)%w=true ->evaluate(YAf YPs,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s)as fuel;revert s r t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s r t ->L Width Nn Pos E;unfold YAf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ybs5 s n L Nn),Pos in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:C;[injection E as<- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(Ybs2(dec_clock s)n Nn L Width)as(u&B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B)as Fuel;change(clock u<=clock s-1)in Fuel.
apply(IH(clock u)ltac:(lia)u r t eq_refl);try assumption.
- pose proof(Yb0I(dec_clock s)u _ _ _ L Width Nn B)as Next;rewrite !Ybs4 in Next;exact Next.
- exact(kept_word(strlit "width")(snd YPs)(dec_clock s)u _ eq_refl B Width).
- exact(kept_word(strlit "n")(snd YPs)(dec_clock s)u _ eq_refl B Nn).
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
Import QU QdP QT QmU.
Open Scope N_scope.
Import QaF7 QaEy Qbu QJ QQ Qap QaA QaR Qa6D Qa6C Qko QaF9 QaFA Qb5.
Definition halfword:N:=9223372036854775808.
Definition Ybs7 {F} (s:state 64 F)n w l:=Ya s(strlit "n")n/\Ya s(strlit "width")w/\Ya s(strlit "left")l/\ w2n n<halfword/\0<w2n w<=halfword/\w2n l<=w2n n.
Lemma Ybs8 {F} (s t:state 64 F)n w l bit:Ybs7 s n w l ->eval s(fst YPs)=Some(ValWord bit) ->bit<>n2w 0 ->evaluate(snd YPs,dec_clock s)=(None,t) ->exists next,Ybs7 t n w next/\w2n l<w2n next.
Proof.
intros(Nn&W&L&Size&Width&Range)G Nz Run.
assert(Less:w2n l<w2n n)by(apply(Ybri s _ _ l n bit L Nn);try assumption;change(INT_MIN 64)with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w))by(apply Yb0J;unfold halfword in*;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w))by(apply Yb0J;unfold halfword in*;lia).
exists next;split;[|lia];unfold Ybs7;split;[exact(kept_word(strlit "n")(snd YPs)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word(strlit "width")(snd YPs)(dec_clock s)t w eq_refl Run W)|].
split;[exact(Yb0I(dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition Ybs9:=row_cost YPs Ybrh halfword.
Lemma YbsA {F} (s:state 64 F)n w l:mapped s ->Ybs7 s n w l ->Ybr s(YAf YPs)Ybs9.
Proof.
intros M H r t k E NT W;set(inv:=fun(st:state 64 F)d=>mapped st/\ exists left,Ybs7 st n w left/\ d=halfword-w2n left).
eapply N.le_trans with(m:=row_cost YPs Ybrh(halfword-w2n l));[|unfold Ybs9,row_cost;nia].
eapply(YnU YF(fst YPs)(snd YPs)inv Ybrh); [|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u(Map&old&Inputs& ->)G NZ Fuel Run Good.
split.
- intros h Grade;exact(Ybrg Ybrh merge_pass_checked(dec_clock st)result u h Map Run Good Grade).
- destruct Inputs as(Nn&Wh&L&Size&Width&Range).
assert(Less:w2n old<w2n n)by(eapply Ybri;[exact L|exact Nn|change(INT_MIN 64)with halfword;lia|change(INT_MIN 64)with halfword;lia|exact G|exact NZ]).
destruct result as[exit|];[destruct exit|];try solve[lia].
+exfalso;assert(Free:Yazx(snd YPs))by(rewrite Yb0F;unfold Yb0B;repeat first[apply Yazz|apply Yb00|solve[intros F0;apply Yas0]|solve[intros F0;apply YEU;reflexivity]]).
exact(Free F _ _ Run).
+destruct(Ybs8 st u n w old bit ltac:(repeat first[assumption|split])G NZ Run)as(next&Inputs&Grow).
exists(halfword-w2n next);split;[lia|split;[exact(YI _ _ _ _ Run Map)|exists next;auto]].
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
Import QU QdP QT Qdc.
Open Scope N_scope.
Import QaF7 QJ QQ QaA QaR Qa6D QaF9 Qmz Qb5 Qpt QaFD QaFE QaFB QaFC.
Definition YWa(e:N):word 64:=n2w(2^e).
Lemma YbsB e:e<=63 ->0<w2n(YWa e)<=halfword.
Proof.
intro Le;unfold YWa;rewrite w2n_n2w.
assert(B:2^e<=2^63)by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma YbsC e:(YWa e*n2w 2)%w=YWa(N.succ e).
Proof. unfold YWa;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition YbsD:=2+(1+(Ybs9+Ybrj)).
Lemma YbsE {F} (s:state 64 F)n e:mapped s ->Ya s(strlit "width")(YWa e) ->Ya s(strlit "n")n ->w2n n<halfword ->e<=63 ->Ybr s(snd Yty)YbsD.
Proof.
intros M Wh Nn Size Exp;rewrite Yb08;intros r t k E NT W;refine(YpU _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as<-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(YrZ st Yb05 Yb07 Ybs9 Ybrj).
- apply(YbsA st n(YWa e)(n2w 0)M);unfold Ybs7,Ya,st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first[assumption|reflexivity|apply YbsB;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget Yb07 z Yb07 Ybrj swap_checked z res fin cost(reached_root _ _)_);exact(YI _ st _ _ Run M).
Qed.
Lemma YbsF {F} (s:state 64 F)n w:Ya s(strlit "width")w ->Ya s(strlit "n")n ->eval s(fst Yty)=Some(ValWord(if(w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst Yty)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma YbsG {F} (s t:state 64 F)n bit r:Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n ->eval s(fst Yty)=Some(ValWord bit) ->bit<>n2w 0 ->evaluate(snd Yty,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(YbsF s n _ W Nn)in G;destruct((n2w 0<n)%w)eqn:Pos;[|injection G as<-;contradiction].
rewrite Yb08 in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals(locals s|+ (strlit "left",ValWord(n2w 0)))s)with st in E.
destruct(evaluate(Seq Yb05 Yb07,st))as[res mid]eqn:Seq;injection E as<- _.
rewrite evaluate_eqn in Seq;cbn[evaluate_body]in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(Yb05,st))as[out fin]eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(Ybs6 st n out fin);[| | |exact Pos|exact Pass];unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
subst;injection Seq as<- _;reflexivity.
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
Import QU QdP QT QmU.
Open Scope N_scope.
Import QaF7 QaEy Qbu QJ QQ Qap QaA QaR Qa6D Qa6C Qko Qb5 QaFE QaFC QaFF QbY.
Definition YbsH:=row_cost Yty YbsD 65.
Theorem YbsI {F} (s:state 64 F)n e:mapped s ->Ya s(strlit "n")n ->Ya s(strlit "width")(YWa e) ->w2n n<halfword ->e<=64 ->Ybr s(YAf Yty)YbsH.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun(st:state 64 F)d=>mapped st/\ Ya st(strlit "n")n/\ exists exp,exp<=64/\Ya st(strlit "width")(YWa exp) /\d=65-exp).
eapply N.le_trans with(m:=row_cost Yty YbsD(65-e));[|unfold YbsH,row_cost;nia].
eapply(YnU YF(fst Yty)(snd Yty)inv YbsD); [|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u(Map&Nslot&exp&Bound&Width& ->)G Nz Fuel Run Good.
destruct(N.eq_dec exp 64)as[->|Ne].
{ change(YWa 64)with(n2w 0:word 64)in Width.
exfalso;apply Good;exact(YbsG(dec_clock st)u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(YbsE(dec_clock st)n exp Map Width Nslot Size ltac:(lia)res u h Run Good Grade).
- destruct res as[exit|];[destruct exit|];try solve[lia].
+exfalso;assert(Free:Yazx(snd Yty))by(rewrite Yb08;repeat first[apply Yazz|apply Yb00|solve[intros F0;apply Yas0]|solve[intros F0;apply YEU;reflexivity]]).
exact(Free F _ _ Run).
+exists(65-N.succ exp);split;[lia|split;[exact(YI _ _ _ _ Run Map)|]].
split;[exact(kept_word(strlit "n")(snd Yty)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite<-YbsC;exact(Yb09(dec_clock st)u(YWa exp)Width Run)|reflexivity]].
Qed.
Lemma YbsJ n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64))with 1%Z;unfold Zs.
destruct(N.leb_spec(INT_MIN 64)(w2n n))as[On|Off];[|change(INT_MIN 64)with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem YbsK {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->Ya s(strlit "width")(n2w 1) ->Ybr s(YAf Yty)YbsH.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases(w2n n)halfword)as[Small|Large].
- exact(YbsI s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold YAf in W;rewrite YaW in W;cbn[work_layer]in W.
unfold Yan in W;rewrite(YbsF s n _ Wh Nn),(YbsJ n Large)in W.
change(Some(YF(YAf Yty)+0)=Some k)in W;injection W as<-;unfold YbsH,row_cost;lia.
Qed.
End QaFG.
Module Qzq.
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
Import QU QdP QT Qdc.
Open Scope N_scope.
Import QaF7 QaEy Qbu QJ QQ Qap QaA QaR Qa6D QaF9 Qmz Qb5 Qpt Qkw Qbe QaFC QaFF QbY QaFG Qzl QAS.
Lemma YbsL {F} (s:state 64 F):mapped s ->Ya s(strlit "width")(n2w 1) ->Ybr s(YAf Yty)YbsH.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n"))as[v|]eqn:Nn;[destruct v as[a|fs|nm fs];[destruct a as[n];exact(YbsK s n M Nn Wh)| |]|].
all:assert(G:eval s(fst Yty)=None)by(change(fst Yty)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite Wh,Nn;reflexivity).
all:intros r t k E Nt W;unfold YAf in W;rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W;rewrite G in W;change(Some(YF(YAf Yty)+0)=Some k)in W;injection W as<-;unfold YbsH,row_cost;lia.
Qed.
Definition YbsM {F} p k:=@Yb9 F YF p k.
Lemma YbsN {F}:@YbsM F(Dec(strlit "width")One(Const(n2w 1))Ybrm) (2+(1+(YbsH+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as<-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(YrZ st(YAf Yty)Ybrl YbsH 3825909825659).
- apply YbsL;[exact M|unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget Ybrl u Ybrl 3825909825659 _ u out fin cost(reached_root _ _)_).
+vm_compute;reflexivity.
+exact(YI _ st _ _ Run M).
Qed.
Lemma YbsO {F} key sh e p cost:@YbsM F p cost -> @YbsM F(Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(YpU _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P(set_var key v s)o u h M).
Qed.
Lemma YbsP {F} key sh f args p a b:YtB f=Some a ->@YbsM F p b -> @YbsM F(DecCall key sh f args p)(YF(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(Yai1 _ _ _ _ _ _ _ s(fun _ _=>True)M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(Yau7 _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P(set_var key v(set_locals(locals s)u))rr tt kk Map).
Qed.
Lemma YbsQ {F} a b k rest:YbqR a=Some k ->@YbsM F b rest ->@YbsM F(Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply YrZ.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk(reached_root _ _)M).
- intros u Run rr tt kk;exact(P u rr tt kk(YI a s u None Run M)).
Qed.
Definition YbsR:=normal_quote_using(fun(_:exp 64) (_:prog 64)=>Some((YF(YAf Yty)+YbsD)*65))YtB Ybrk.
Definition YbsS:=Ybrp YbsR.
Lemma YbsT {F} p x y:@YbsM F p x ->x=y ->@YbsM F p y.
Proof. intros S<-;exact S. Qed.
Theorem YbsU {F}:@YbsM F Ybrk YbsS.
Proof.
eapply YbsT.
- unfold Ybrk,Yh;cbn[guestFn_sort_elems body].
eapply YbsQ;[exact Ybrq|].
eapply YbsP;[exact(ltac:(vm_compute;reflexivity):YtB(strlit "heap_mark")=Some 2)|].
eapply YbsP;[exact(ltac:(vm_compute;reflexivity):YtB(strlit "alloc")=Some 84)|].
do 2 eapply YbsO;exact(@YbsN F).
- vm_compute;reflexivity.
Qed.
End Qzq.
Module QaFH.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ QZd Qv2 Qoa Qq6 QbQ Qbq.
Open Scope N_scope.
Definition YbsV:=map strlit["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=Yaux|+ (strlit "decode_witness_to_mpt",YafH).
Definition YbsW:=fold_left YQ2 YbsV storage_seed.
Definition YbsX:=YaN YbsW(strlit "idx_start_storage").
Definition YbsY:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque Yi Yaux YafH.
Lemma YbsZ {F} root(s:state 64 F):Yb0 root s(Yh guestFn_decode_witness_to_mpt)YafH ->Yik root s(YaN YbsW).
Proof.
intro Paid;unfold YbsW;apply(Ypf YQ2(fun m=>Yik root s(YaN m)) (YarX root s)).
unfold storage_seed;apply(Y38 root s Yaux(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One YafH).
- intros f ps p sh n D Q;apply YdP;exact(Yauy _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:YbsX=Some YbsY.
Proof. vm_compute;reflexivity. Qed.
Lemma Ybsa {F} root(s:state 64 F):Yb0 root s(Yh guestFn_decode_witness_to_mpt)YafH ->Yb0 root s(Yh guestFn_idx_start_storage)YbsY.
Proof.
intro H;refine(YbsZ root s H(strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)]_(Comb[One;One;One;One])_ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End QaFH.
Module QzD.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ Qv2 QbQ Qbe.
Open Scope N_scope.
Import Qap QkF QaFH Qa5b Q8f Qzk QT6 Qxz.
Example shared_index_matches:YbsY=Yasp.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YaN Yh Yasp builder_table builder_work Yatu Yi YbqW.
Lemma Ybsb {F} root(s:state 64 F):Yb0 root s(Yh guestFn_decode_witness_to_mpt)YafH ->Yb0 root s(Yh guestFn_update_builder_from_tx)builder_work.
Proof.
intro W;apply(@YUn F root s YatK 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold YatK in Q;destruct(decide _)as[->|Diff].
- apply(f_equal(fun x:option N=>match x with Some j=>j|None=>0 end))in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;rewrite<-shared_index_matches;exact(Ybsa root s W).
- apply YdP;exact(YatM _ _ _ _ _ D Q).
Qed.
Lemma Ybsc {F} root(s:state 64 F):Yb0 root s(Yh guestFn_decode_witness_to_mpt)YafH ->Yb0 root s(Yh guestFn_incorporate_tx_into_block)YbqW.
Proof.
intro H;apply(@YND F root s(YaED YF) (YbqU builder_work Yatu));[|apply YSo|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold YbqU in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact(Ybsb root s H).
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;apply YdP,Yatw.
Qed.
End QzD.
Module QaFI.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7.
Import HostMemory.
Import FrameIterationWork.
Definition Ybsd:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.
Definition Ybse:N:=112052740678870718062193846407235022536971757730758224706204111040471291219442777.
End QaFI.
Module QaFJ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7.
Import HostMemory.
Import FrameIterationWork.
Import Qv2.
Definition Ybsf:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End QaFJ.
Module Qzz.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7 Qkw Qzx.
Import HostMemory.
Import FrameIterationWork.
Import Qzl Qml Qlo Qzk Qzq Qv2 QaFI QaFJ.
Definition Ybsg:=Ybrp(Yau5 YbsS).
Example counted_access_checked:Yau5 YbsS=Some Ybsg.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbqT Ybsf Ybrt Ybsg Ybrr Y8S YbqW Ybsd.
End Qzz.
Module QaFK.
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
Import QT QN QU QjF QbJ Qfr Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qfr.
Import QaAB QRz Qer FrameIterationWork Qa5 Qwc QJ.
Definition Ybsh(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=match YaTB leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition Ybsi(b:word 8):=match Yf6(w2w b)dispatcher with Some(_,Some leaf)=>Ybsh Yi leaf|_=>None end.
Lemma Ybsj tab leaf w:Ybsh tab leaf=Some w ->exists f p,leaf=Yki f/\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold Ybsh;destruct(YaTB leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ybsk {F} (s t:state 64 F)b w j n:mapped s ->YayZ s ->Ybsi b=Some w ->YeY s n ->YsQ(dec_clock s)t(opcode_returned b j) ->exists m,YeY t m/\m+w2n w<=n.
Proof.
intros M Layout Q Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(YayF s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaI s ev rec tail)by(repeat split;assumption).
unfold Ybsi in Q;destruct(Yf6(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybsj _ _ _ Q)as(f&p&Leaf&L&Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(Yly _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(YaT6 _ _ entry z rv(proj1 M)L Run)as(v&u&Body&Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ys5 s st _ _ _ eq_refl Ch)as(Cs&Before);destruct(YbU9 p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch)Body)as(Cu&Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(Ys5 u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et&Ct&Next) &After).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFK.
Module QLY.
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
Import QT QN QU QjF QbJ Qfr Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QbL Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qfr.
Import QRz Qer FrameIterationWork Qa5 QJ.
Import QaAH QaFK QLB QbK QfX Qa61.
Lemma Ybsl {F} f b(s t:state 64 F)tag val:lookup_code(code s)f(@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->evaluate(Yki f,s)=(Some(Exception tag val),t) ->exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\Yx t=Yx u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[Yki evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma Ybsm {F} (s t:state 64 F)ev rec tail b w tag err:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->Ya s(strlit "op")(w2w b) ->Ybsi b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->YbUk s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold Ybsi in Q.
destruct(Yf6(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybsj _ _ _ Q)as(f&p&Leaf&L&Paid).
destruct(Yly _ _ _ R s Op)as(_&Route&_);rewrite Route,Leaf in Run.
rewrite<-(proj1 M)in L;destruct(Ybsl _ _ _ _ _ _ L Run)as(u&Body&Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(Ys5 s en _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbUm p w Paid Pos en u ev rec tail tag err M Ce Place Body)as(Cu&Debit).
destruct(YbUl u t ev rec tail Same Cu)as(Ct&End).
change(Ygn en ev rec)with(Ygn s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem Ybsn {F} (s t:state 64 F)b w n:mapped s ->empty_word s ->YayZ s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygn s ev rec=1) ->Ybsi b=Some w ->0<w2n w ->YeY s n ->YayI(dec_clock s)t b ->exists m,YeY t m/\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot(pc&u&z&exn&Run&Handler&End).
destruct(YayF s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaI s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ys5 s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(Ybsm en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run)as(Cz&Debit).
change(Ygn en ev rec)with(Ygn s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(YtF _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh5 caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(Ys5 z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yayd inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(Ygn inner ev rec)with(Ygn z ev rec)in Pay.
destruct(Ys5 fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QLY.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4.
Import Qer FrameIterationWork Qa5 Qyb QJ.
Import QaFK.
Import SourceSemantics.
Definition Ybso b:=match Ybsi b with Some w=>0<? w2n w|None=>false end.
Definition YQt e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>Ybso b=false end/\YayQ e.
End QxS.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QE9 QEY Qao.
Definition Ybsp {F} (s t:state 64 F)ev rec tail(r:option(result 64)):Prop:=match r with|None=>YaI t ev rec tail/\YgY t((ev,rec)::tail)<=YgY s((ev,rec)::tail) |Some(Exception tag err)=>tag=strlit "EvmErr" ->Yx t=Yx s|_=>True end.
Theorem Ybsq {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->Ybsp s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_word")=Some([(strlit "w",One)],(Yh guestFn_stack_push_word,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as<- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_&&_)%bool in Outer;[|injection Outer as<- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as<- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_word))in Outer;cbn[Yh guestFn_stack_push_word body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(Ys5 s x ev rec tail eq_refl Ch)as(Cx&W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x))as[[out|]u]eqn:Push;pose proof(YbV8 x u ev rec tail args _ M Cx Place(YbVA s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as<- <-;exact I].
+exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(Ync p eq_refl _ _ _ Push)end.
+injection Outer as<- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as<- <-;exact I].
destruct(negb _)in Outer;[injection Outer as<- <-;exact I|];injection Outer as<- <-;destruct Eff as(Cu&Bound).
split;[exact(proj1(Ys5 u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(YgY u((ev,rec)::tail)<=YgY s((ev,rec)::tail));lia].
Qed.
End QaFL.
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
Import QT QN QjF QbJ QcE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QcE QE9 QEY Qao QaFL.
Definition Ybsr cond lhs rhs:prog 64:=If cond(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma Ybss {F} (s t:state 64 F)ev rec tail cond lhs rhs r:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(Ybsr cond lhs rhs,s)=(r,t) ->Ybsp s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn[Ybsr evaluate_body]in R.
destruct(eval s cond)as[[[w]| | ]|];try solve[injection R as<- <-;exact I].
destruct(negb _)in R;[exact(YbV8 s t ev rec tail lhs r M Ch P Lay R)|exact(YbV8 s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem Ybst {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->Ybsp s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_bool")=Some([(strlit "b",One)],(Yh guestFn_stack_push_bool,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as<- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_&&_)%bool in Outer;[|injection Outer as<- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as<- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_bool))in Outer;cbn[Yh guestFn_stack_push_bool body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(Ys5 s x ev rec tail eq_refl Ch)as(Cx&W).
lazymatch type of Outer with context[evaluate(If ?g(Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(Ybsr g lhs rhs,x))as[[out|]u]eqn:Push;change(evaluate(Ybsr g lhs rhs,x))with(evaluate(If g(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x))in Push;rewrite Push in Outer;pose proof(Ybss x u ev rec tail g lhs rhs _ M Cx Place(YbVA s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as<- <-;exact I].
+exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(YiI p eq_refl _ _ _ Push)end.
+injection Outer as<- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as<- <-;exact I].
destruct(negb _)in Outer;[injection Outer as<- <-;exact I|];injection Outer as<- <-;destruct Eff as(Cu&Bound).
split;[exact(proj1(Ys5 u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(YgY u((ev,rec)::tail)<=YgY s((ev,rec)::tail));lia].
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 QaAB Qbb QaFM QE9 QaFL.
Definition Ybsu f args q:=Seq(Call(Some(None,None))f args)q:prog 64.
Definition Ybsv(p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) |p=Ybsu(fst v)(fst(snd v))(snd(snd v))}:=match p as z return option {v|z=Ybsu(fst v)(fst(snd v))(snd(snd v))} with|Seq(Call(Some(None,None))f args)q=>Some(exist _(f,(args,q))eq_refl) |_=>None end.
Definition Ybsw f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition Ybsx p:=match Ybsv p with|Some(exist _(f,(_,q))_)=>Ybsw f&&cap_check YbU5[]YbU3 q|None=>false end.
Definition Ybsy(r:option(result 64)):=match r with|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma Ybsz {F} p(s t:state 64 F)ev rec tail r:Ybsx p=true ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(p,s)=(r,t) ->Ybsy r ->YaI t ev rec tail/\YgY t((ev,rec)::tail)<=YgY s((ev,rec)::tail).
Proof.
unfold Ybsx;destruct(Ybsv p)as[[[f[args q]]Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as[PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn[Ybsu evaluate_body fst snd]in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None))f args:prog 64)in*;destruct(evaluate(c,s))as[[out|]u]eqn:P.
- injection Run as<- <-;destruct out;cbn[Ybsy]in Seen;try contradiction.
+exfalso;exact(Ync c eq_refl _ _ _ P).
+assert(Same:Yx u=Yx s).
{ unfold Ybsw in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(YbV8 s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(Ybsq s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(Ybst s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(Ys5 _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:YaI u ev rec tail/\YgY u((ev,rec)::tail)<=YgY s((ev,rec)::tail)).
{ unfold Ybsw in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(YbV8 s u ev rec tail args _ M Ch Place Layout P).
- exact(Ybsq s u ev rec tail args _ M Ch Place Layout P).
- exact(Ybst s u ev rec tail args _ M Ch Place Layout P). }
exact(YbSr ev rec tail _ YbU5 YbU3 Place YbU4(YbU6 _ _ _ _ Place)q[]Finish u t r(YI _ _ _ _ P M) (fun k In=>False_rect _ In)Bound Run).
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QE9 QEY QaFN Qbf.
Fixpoint computed_push_suffix(p:prog 64):bool:=match p with|Dec _ _ _ q=>computed_push_suffix q|DecCall _ _ f _ q=>arithmetic_reader 5 f&&computed_push_suffix q|_=>Ybsx p end.
Lemma Ybt0 {F} p:computed_push_suffix p=true ->forall(s t:state 64 F)ev rec tail r,mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(p,s)=(r,t) ->Ybsy r ->YaI t ev rec tail/\YgY t((ev,rec)::tail)<=YgY s((ev,rec)::tail).
Proof.
induction p;cbn[computed_push_suffix];try solve[intros;eapply Ybsz;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(Ys5 st x _ _ _ eq_refl Ch)as(Cx&Before);destruct(IHp Q x u ev rec tail _ M Cx Place(YbVA st x _ _ _ eq_refl Layout)B Seen)as(Cu&Bound)end.
lazymatch goal with|-YaI ?last _ _ _/\ _=>destruct(Ys5 u last _ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia]end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as[Read Next].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
assert(Mem:Yx u=Yx st)by(exact(Yb2 5 _ Read _ _ _ _ L _ _ o(proj1 M:code(set_locals ls(dec_clock st))=Yi)B)).
destruct(Ys5 st u _ _ _ Mem Ch)as(Cu&Before).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
+destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(Ys5 u x _ _ _ eq_refl Cu)as(Cx&Enter);destruct(IHp Next x y ev rec tail _(YI _ _ _ _ B M:mapped x)Cx Place(YbVA st x _ _ _ Mem Layout)Y Seen)as(Cy&Bound)end.
lazymatch goal with|-YaI ?last _ _ _/\ _=>destruct(Ys5 y last _ _ _ eq_refl Cy)as(Ct&Eq);split;[exact Ct|lia]end.
+injection E as<- <-;lazymatch goal with|-YaI ?last _ _ _/\ _=>destruct(Ys5 u last _ _ _ eq_refl Cu)as(Ct&Eq);split;[exact Ct|lia]end.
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
Import QT QN QjF QbJ Qfr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Q1y Qbn QBk Qw4 Qfr Qbb QaFO QaFN QEY QE9 QaAG QaAH.
Definition Ybt1 p:=match YaTD p with|Some(exist _(w,q)_)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma Ybt2 {F} q w(s paid t:state 64 F)ev rec tail rv r:computed_push_suffix q=true ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(Yh guestFn_charge_gas,set_locals(FEMPTY|+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->evaluate(q,set_locals(locals s)paid)=(r,t) ->Ybsy r ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+w2n w<=YgY s((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ys5 s entry _ _ _ eq_refl Ch)as(Ce&Before).
destruct(YbNB entry paid ev rec tail w rv M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVB entry paid ev rec tail rv(proj1 Ce) (YbVA s entry _ _ _ eq_refl Layout)Pay)as Lp.
set(x:=set_locals(locals s)paid)in*.
destruct(Ys5 paid x _ _ _ eq_refl Cp)as(Cx&Wx).
destruct(Ybt0 q Q x t ev rec tail r(YI _ _ _ _ Pay M:mapped x)Cx Place(YbVA paid x _ _ _ eq_refl Lp)Rest Seen)as(Ct&Bound);split;[exact Ct|lia].
Qed.
Theorem Ybt3 {F} p w(s t:state 64 F)ev rec tail ret:Ybt1 p=Some w ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+w2n w<=YgY s((ev,rec)::tail).
Proof.
unfold Ybt1;destruct(YaTD p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]M Ch Place Layout R;rewrite Eq in R.
destruct(YaSx _ _ _ _ _ q s t ret(proj1 M) (YaTE w)R)as(v&paid&Pay&Rest).
exact(Ybt2 q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem Ybt4 {F} p w(s t:state 64 F)ev rec tail err:Ybt1 p=Some w ->0<w2n w ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbUk s t ev rec tail.
Proof.
unfold Ybt1;destruct(YaTD p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=YaTE w);rewrite<-(proj1 M)in L.
destruct(YbUi _ _ _ _ _ _ s t _ err L R)as[(u&Failed&End)|(v&paid&Pay&Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(YbUl s t _ _ _(eq_trans End(YbND st u _ err(proj1 M)Failed))Ch)end.
- destruct(Ybt2 q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl)as(Ct&Bound).
assert(B:Ygn s ev rec<=1)by(unfold Ygn;destruct(_&&_)%bool;lia);split;[exact Ct|lia].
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
Import QT QN Qa1 Qam QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab QbR Qa3 Qa2j QaA7 QaA6 Qe0 Qbn Qw4 Qc2 Qbb QE9 Ql5.
Lemma Ybt5 {F} (s t:state 64 F)sp ret:eval s(Ybb(strlit "ev")16)=Some(ValWord sp) ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Body&_).
change(eval s(Ybb(strlit "ev")16)=Some v)in Read;rewrite Stack in Read;injection Read as<-.
destruct(YNV _ _ _ _ _ _ _ Body)as(Guard&_).
destruct(N.eq_dec(w2n sp)0)as[Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change(Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64))in Guard;discriminate Guard.
Qed.
Theorem Ybt6 {F} (s t:state 64 F)ev rec tail v:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->YUd t ev rec tail.
Proof.
intros M Ch Place(base&sp&cap&Region&B&S&C&Height&Range&Arena)Run.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycm _ _ _ M(proj1 Place));vm_compute;congruence).
pose proof(Ye1 _ ev 16 sp(proj1 Ch)D S)as Read.
pose proof(Ybt5 s t sp v Read Run)as Pos.
destruct(YFC s t ev sp v(proj1 Ch)Read Run)as(Gl&New&Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold Yj;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold Yj;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in*;rewrite Gl;exact Arena.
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
Import QT QN Qax QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 QHV Qbn Qw4 QaAB Qbb QE9.
Import QaFP QaFQ QEY QaAG QlD QaAH.
Fixpoint pop_push_charge p:=match p with|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then pop_push_charge q else None|Seq _ _=>Ybt1 p|_=>None end.
Theorem Ybt7 {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F)ev rec tail ret,mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+w2n w<=YgY s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(Ybt3 _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&L&Pop&End& ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YGf L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Ys5 start st _ _ _ eq_refl Ch)as(Cs&Initial);destruct(YbU7 st z ev rec tail _ M Cs Place Pop)as(Cz&After);pose proof(Ybt6 st z ev rec tail _ M Cs Place(YbVA start st _ _ _ eq_refl Layout)Pop)as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(Ys5 z st _ _ _ eq_refl Cz)as(Ce&Enter);destruct(IHp Q st u ev rec tail _(YI _ _ _ _ Pop M)Ce Place(YbVA z st _ _ _ eq_refl Lz)End)as(Cu&Paid)end.
lazymatch goal with|-YaI ?last _ _ _/\ _=>destruct(Ys5 u last _ _ _ eq_refl Cu)as(Cf&Final);split;[exact Cf|lia]end.
Qed.
Theorem Ybt8 {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail err,mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbUk s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(Ybt4 _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yh guestFn_stack_pop,(FEMPTY,YbTw))).
{ unfold lookup_code;rewrite(proj1 M),YGf;match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YbUh _ _ _[]_ _ _ _ start fin[] (strlit "EvmErr")err eq_refl L Run)as[(u&Bad&End)|(v&u&z&Pop&Body&End)].
+lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YQF st u(strlit "EvmErr")err(proj1 M)Bad)as Same end.
exact(YbUl start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Ys5 start st _ _ _ eq_refl Ch)as(Cs&W);destruct(YbU7 st u ev rec tail v M Cs Place Pop)as(Cu&EqW);pose proof(YbUj st u ev rec tail v M Cs Place Pop)as Bit;pose proof(Ybt6 st u ev rec tail v M Cs Place(YbVA start st _ _ _ eq_refl Layout)Pop)as Lu;change(Ygn st ev rec)with(Ygn start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ys5 u st _ _ _ eq_refl Cu)as(Ce&Enter);destruct(IHp Q Pos st z ev rec tail err(YI _ _ _ _ Pop M)Ce Place(YbVA u st _ _ _ eq_refl Lu)Body)as(Cz&Paid);change(Ygn st ev rec)with(Ygn u ev rec)in Paid end.
destruct(YbUl z fin ev rec tail End Cz)as(Cf&Final).
split;[exact Cf|lia].
Qed.
End QaFR.
Module Q9a.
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
Import QT QN QU QjF QbJ Qfr Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QbL Qab Qw5 QbR Qa3 QfX Qa2j QaA7 QaA6 Qbn Qw4 Qfr.
Import QRz Qer FrameIterationWork Qa5 Qwc QJ.
Import QaFR QEY QE9.
Definition Ybt9 {F} (s:state 64 F):=forall ev rec tail,YaI s ev rec tail ->YUd s ev rec tail.
Definition push_leaf(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=match YaTB leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition YbtA(b:word 8):=match Yf6(w2w b)dispatcher with Some(_,Some leaf)=>push_leaf Yi leaf|_=>None end.
Lemma YbtB tab leaf w:push_leaf tab leaf=Some w ->exists f p,leaf=Yki f/\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(YaTB leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YbtC {F} (s t:state 64 F)b w j n:mapped s ->YayZ s ->Ybt9 s ->YbtA b=Some w ->YeY s n ->YsQ(dec_clock s)t(opcode_returned b j) ->exists m,YeY t m/\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(YayF s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaI s ev rec tail)by(repeat split;assumption).
unfold YbtA in Q;destruct(Yf6(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YbtB _ _ _ Q)as(f&p&Leaf&L&Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(Yly _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(YaT6 _ _ entry z rv(proj1 M)L Run)as(v&u&Body&Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ys5 s st _ _ _ eq_refl Ch)as(Cs&Before);destruct(Ybt7 p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch) (YbVA s st _ _ _ eq_refl(Operands _ _ _ Ch))Body)as(Cu&Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(Ys5 u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et&Ct&Next) &After).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
Import QLY Qa61 QaAH QbK QLB.
Lemma YbtD {F} (s t:state 64 F)ev rec tail b w err:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->Ya s(strlit "op")(w2w b) ->YbtA b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbUk s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold YbtA in Q.
destruct(Yf6(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(YbtB _ _ _ Q)as(f&p&Leaf&L&Paid).
destruct(Yly _ _ _ R s Op)as(_&Route&_);rewrite Route,Leaf in Run.
rewrite<-(proj1 M)in L;destruct(Ybsl _ _ _ _ _ _ L Run)as(u&Body&Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(Ys5 s en _ _ _ eq_refl Ch)as(Ce&W).
destruct(Ybt8 p w Paid Pos en u ev rec tail err M Ce Place(YbVA s en _ _ _ eq_refl Operands)Body)as(Cu&Debit).
destruct(YbUl u t ev rec tail Same Cu)as(Ct&End).
change(Ygn en ev rec)with(Ygn s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem YbtE {F} (s t:state 64 F)b w n:mapped s ->empty_word s ->YayZ s ->Ybt9 s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygn s ev rec=1) ->YbtA b=Some w ->0<w2n w ->YeY s n ->YayI(dec_clock s)t b ->exists m,YeY t m/\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot(pc&u&z&exn&Run&Handler&End).
destruct(YayF s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaI s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ys5 s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(YbtD en z ev rec tail b w exn M Ce Layout(YbVA s en _ _ _ eq_refl(Operands _ _ _ Ch))eq_refl Q Pos Run)as(Cz&Debit).
change(Ygn en ev rec)with(Ygn s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(YtF _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh5 caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(Ys5 z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yayd inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(Ygn inner ev rec)with(Ygn z ev rec)in Pay.
destruct(Ys5 fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Q9a.
Module QxY.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4.
Import Qer FrameIterationWork Qa5 QJ.
Import SourceSemantics.
Import Q9a.
Definition YbtF b:=match YbtA b with Some w=>0<? w2n w|None=>false end.
Definition YQH e:=match e with opcode_failed b _ _|opcode_returned b _=>YbtF b|_=>false end.
End QxY.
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
Import QT QN QU QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields Qaa.
Import alignment.
Import QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qjb Qbn Qw4 Qbb QE9 QMj Qad Qn3 QMP Qot QaFN QEY.
Lemma YbtG {F} (s t:state 64 F)ev rec tail:globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->YaI t ev rec tail/\YgY t((ev,rec)::tail)=YgY s((ev,rec)::tail) /\YUd t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(YbTz ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
destruct Ch as(Ev&Cur&Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(YaxZ s t ev rec _ _ Chain(fun f I=>proj2(Cells f I))W).
- split;[exact(Y6z s t _ _ Cells W)|apply(YbV9 s t _ _ _ G);[|exact Layout]].
pose proof(proj1(Yayb _ _ _ Place))as Room;destruct Place as(_&Low&_);intros i In;unfold Yj;apply W;destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
Qed.
Theorem YbtH {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YRs,s)=(Some(panSem.Return ret),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)<=YgY s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(YbVL s t hp n ret M Hp Cap N Run)as(x&last&Mx&Mem&G&Mk&Tmp&Len&Fit&R&End).
destruct(YbVN x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u&z&Mu&Gu&Outside&Push&Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(YbtG s u ev rec tail Globals Keep Ch Place Layout)as(Cu&Eq&Lu).
destruct(Ybsz YSF u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push I)as(Cz&Bound).
destruct(Ys5 z t _ _ _(eq_trans End Last)Cz)as(Ct&Final);split;[exact Ct|lia].
Qed.
End QaFS.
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
Import QT QN QU QjF QbJ Qfr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Q1y Qbn QBk Qw4 Qfr Qbb Qjo QE9 QMj Qad QEY QaFS.
Theorem YbtI {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(panSem.Return ret),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+w2n(YbVC n)<=YgY s((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YbVD s n N)in Run.
destruct(YaSx _ _ _ _ _ _ s t ret(proj1 M) (YaTE(YbVC n))Run)as(v&paid&Pay&Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(Ys5 s entry _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbNB entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVB entry paid _ _ _ _(proj1 Ce)(YbVA s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YIX entry paid ev v(proj1 Ce)Pay)as(G&_).
set(x:=set_locals(locals s)paid)in Tail.
destruct(Ys5 paid x _ _ _ eq_refl Cp)as(Cx&Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(YbtH x t ev rec tail hp n ret(YI _ _ _ _ Pay M)Cx Place(YbVA paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct&Bound);split;[exact Ct|lia].
Qed.
End QaFT.
Module Q0A.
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
Import QT QN QU QjF QbJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4 Qbb.
Definition YbtJ(b:N):exp 64:=if b=?95 then Const(n2w 0)else Op Sub[Var Local(strlit "op");Const(n2w 95)].
Definition push_leaf b:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "op_push")[YbtJ b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=match Yf6(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YbtK:=List.map N.of_nat(List.seq 95 33).
Example reflected_push_routes:List.map routed_leaf YbtK=List.map(fun b=>Some(push_leaf b))YbtK.
Proof. vm_compute;reflexivity. Qed.
Lemma YbtL {A B} (f g:A->B)xs x:List.map f xs=List.map g xs ->List.In x xs ->f x=g x.
Proof. induction xs as[|y ys IH];cbn;[tauto|];intros Eq[<-|In];injection Eq as H T;[exact H|exact(IH T In)]. Qed.
Lemma YbtM b:95<=b<=127 ->routed_leaf b=Some(push_leaf b).
Proof.
intros Range;apply(YbtL _ _ _ _ reflected_push_routes).
unfold YbtK;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YbtN {F} (s:state 64 F)b:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->eval s(YbtJ b)=Some(ValWord(n2w(b-95))).
Proof.
intros Range O;unfold YbtJ;destruct(b=?95)eqn:E.
- apply N.eqb_eq in E;subst;reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 95)%w)=Some(ValWord(n2w(b-95)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 95:word 64)%w)YbtK=List.map(fun i:N=>w2n(n2w(i-95):word 64))YbtK)by(vm_compute;reflexivity).
assert(In:List.In b YbtK)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YbtL _ _ _ _ Table In).
Qed.
End Q0A.
Module Q2y.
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
Import QT QN QU QjF QbJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QE9 QMj Qad QEY QaFT Q0A.
Definition push_locals(n:word 64):=FEMPTY|+ (strlit "nbytes",ValWord n).
Lemma YbtO n:lookup_code Yi(strlit "op_push")[ValWord n]=Some(Yh guestFn_op_push,(push_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_push")=Some([(strlit "nbytes",One)],(Yh guestFn_op_push,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YbtP {F} b(s t:state 64 F)rv:95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(push_leaf b,s)=(Some(panSem.Return rv),t) ->exists v u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(panSem.Return v),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YbtN s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YbtO in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _<-|discriminate Run].
repeat eexists.
Qed.
Theorem YbtQ {F} b(s t:state 64 F)ev rec tail hp rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+w2n(YbVC(n2w(b-95)))<=YgY s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(YbtP b s t rv Range(proj1 M)O Run)as(v&u&Call&End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Ys5 s entry _ _ _ eq_refl Ch)as(Ce&We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(YbtI entry u ev rec tail hp _ v M Ce Place(YbVA s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu&D).
destruct(Ys5 u t _ _ _ End Cu)as(Ct&Wt);split;[exact Ct|lia].
Qed.
End Q2y.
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
Import QT QN QU QjF QbJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QE9 QMj Qad.
Import Parameters.
Import Q2y Qas.
Lemma YbtR {F} (s:state 64 F)ev rec tail:Y7 s ->YUd s ev rec tail ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy/\w2n Yy<=w2n rec.
Proof.
intros(hp&fp&sp& (Hp&Fp&Sp) &Base&Cap&Low&Frame&Scratch&Align) (_&_&_&_&_&_&_&_&_&fp' &sp' &Fp' &Sp' &Bound).
rewrite Fp in Fp';injection Fp' as<-;exists hp;split;[exact Hp|change(w2n hp<=scratchStart/\scratchStart<=w2n rec);lia].
Qed.
Theorem YbtS {F} b(s t:state 64 F)ev rec tail rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->Y7 s ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+w2n(YbVC(n2w(b-95)))<=YgY s((ev,rec)::tail).
Proof.
intros Byte Op M Ch Place Layout Arenas Run;destruct(YbtR s ev rec tail Arenas Layout)as(hp&Hp&Cap&Low).
exact(YbtQ b s t ev rec tail hp rv Byte Op M Ch Place Layout Hp Cap Low Run).
Qed.
End QaFU.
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
Import QT QN QU QjF QbJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QE9 QMj.
Import Parameters.
Import Qas QaFU Q0A.
Definition YbtT(b:N):N:=if b=?95 then 2 else 3.
Lemma YbtU b:95<=b<=127 ->w2n(YbVC(n2w(b-95)))=YbtT b.
Proof.
intros Range.
assert(Table:List.map(fun i=>w2n(YbVC(n2w(i-95))))YbtK=List.map YbtT YbtK)by(vm_compute;reflexivity).
apply(YbtL _ _ _ _ Table);apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Theorem YbtV {F} b(s t:state 64 F)ev rec tail rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->Y7 s ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)+YbtT b<=YgY s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Layout Arenas Run;rewrite<-(YbtU b Range).
exact(YbtS b s t ev rec tail rv Range O M Ch Place Layout Arenas Run).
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
Import QT QN QU QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4.
Import QRz Qer FrameIterationWork Qa5 QJ.
Import QEY Q9a QaFV Qas.
Theorem YbtW {F} (s t:state 64 F)b j n:mapped s ->YayZ s ->Ybt9 s ->Y7 s ->95<=w2n b<=127 ->YeY s n ->YsQ(dec_clock s)t(opcode_returned b j) ->exists m,YeY t m/\m+YbtT(w2n b)<=n.
Proof.
intros M Layout Operands Arenas Range Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(YayF s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaI s ev rec tail)by(repeat split;assumption).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(Ys5 s entry _ _ _ eq_refl Ch)as(Ce&Before).
assert(Op:Ya entry(strlit "op")(n2w(w2n b)))by reflexivity.
destruct(YbtV(w2n b)entry z ev rec tail rv Range Op M Ce(Layout _ _ _ Ch) (YbVA s entry _ _ _ eq_refl(Operands _ _ _ Ch))Arenas Run)as(Cz&Pay).
destruct(Ys5 z t _ _ _(f_equal(@Yx F)End)Cz)as((Et&Ct&Next) &After).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4.
Import Qer FrameIterationWork Qa5 QJ.
Import SourceSemantics.
Definition YbtX(b:word 8):bool:=(95<=?w2n b) && (w2n b<=?127).
Lemma YbtY b:YbtX b=true ->95<=w2n b<=127.
Proof. unfold YbtX;rewrite Bool.andb_true_iff,!N.leb_le;auto. Qed.
End QaFX.
Module QaFY.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT Qom.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAE.
Fixpoint excludes_evm_call(depth:nat) (f:funname):bool:=match depth with O=>false|S d=>match FLOOKUP Yi f with Some(_,(p,_))=>avoids_exception(strlit "EvmErr")(excludes_evm_call d)p|None=>false end end.
Lemma YbtZ {F} depth f(vs:list(panSem.v 64))b ls rt:excludes_evm_call depth f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) -> @YHN(strlit "EvmErr")F b.
Proof.
revert F f vs b ls rt;induction depth as[|d IH];intros F f vs b ls rt A L;[discriminate A|].
cbn[excludes_evm_call]in A;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Lookup;[|discriminate A];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
apply(YDd _(excludes_evm_call d));[intros;eapply IH;eassumption|exact A].
Qed.
Definition Ybta:=map strlit["heap_mark";"alloc";"buffer_read";"u256_from_be";"heap_release"].
Example reflected_push_helpers:List.forallb(excludes_evm_call 5)Ybta=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybtb {F} f(vs:list(panSem.v 64))b ls rt:List.In f Ybta ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YHN(strlit "EvmErr")F b.
Proof.
intros In L;apply(YbtZ 5 f vs b ls rt);[exact(proj1(List.forallb_forall _ _)reflected_push_helpers f In)|exact L].
Qed.
End QaFY.
Module QaFZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QN QaFY QaAE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ybtc {F} name sh f es p(s t:state 64 F)err:List.In f Ybta ->code s=Yi ->evaluate(DecCall name sh f es p,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ evaluate(p,set_var name val(set_locals(locals s)z))=(Some(Exception(strlit "EvmErr")err),u) /\t=YcU s u name.
Proof.
intros In C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate 1.
- destruct(_&&_)%bool;[|discriminate];destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;exact(conj eq_refl(conj Look(conj B(conj U eq_refl)))).
- intros[= -> -> <-];rewrite C in Look;exfalso;exact(Ybtb f vs b ls rt In Look(set_locals ls(dec_clock s))z err C B).
Qed.
Lemma Ybtd {F} f es p(s t:state 64 F)err:List.In f Ybta ->code s=Yi ->evaluate(Seq(Call(Some(None,None))f es)p,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists u,evaluate(Call(Some(None,None))f es,s)=(None,u) /\evaluate(p,u)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros In C;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s))as[[r|]u]eqn:R.
- intros[= -> <-];exfalso;refine(@YDd(strlit "EvmErr")(fun g=>bool_decide(g=f))_ F(Call(Some(None,None))f es)_ s u err C R).
+intros G g vs b ls rt A L;apply bool_decide_spec in A;subst;exact(Ybtb _ _ _ _ _ In L).
+cbn[avoids_exception];apply bool_decide_spec;reflexivity.
- intros Run;exists u;auto.
Qed.
End QaFZ.
Module QOY.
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
Import QT QN QU Qax QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QE9 QMj Qd6 Qad Ql5 Qn3 QMP QaFN QaFS QaFZ QaAS Qbf.
Lemma Ybte {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->evaluate(YRs,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(Ybtc _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOe).
pose proof(YawM s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybtc _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdU entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma Ybtf {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y5m,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdS s x(w2n dst)(w2n n) /\ evaluate(YSF,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y5m with Seq ?p ?q=>destruct(Ybtd(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVK s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(Ybtc _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb2 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ybtd(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVM entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Theorem Ybtg {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YRs,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YaI t ev rec tail/\YgY t((ev,rec)::tail)<=YgY s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(Ybte s t hp n ret M Hp Cap N Run)as(x&last&Mx&Mem&G&Mk&Tmp&Len&Fit&R&End).
destruct(Ybtf x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u&z&Mu&Gu&Outside&Push&Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(YbtG s u ev rec tail Globals Keep Ch Place Layout)as(Cu&Eq&Lu).
destruct(Ybsz YSF u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push eq_refl)as(Cz&Bound).
destruct(Ys5 z t _ _ _(eq_trans End Last)Cz)as(Ct&Final);split;[exact Ct|lia].
Qed.
End QOY.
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
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QjF QbJ Qfr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Q1y Qbn Qw4 Qfr Qbb QaAH Qjo QE9 QMj Qad QEY QOY QaAG.
Theorem Ybth {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YbUk s t ev rec tail.
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YbVD s n N)in Run.
assert(L:=YaTE(YbVC n));rewrite<-(proj1 M)in L.
destruct(YbUi _ _ _ _ _ _ s t(strlit "EvmErr")ret L Run)as[(u&Failed&End)|(v&paid&Pay&Tail)].
{ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(YbND st u _ ret(proj1 M)Failed)as Same end.
exact(YbUl s t ev rec tail(eq_trans End Same)Ch). }
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(Ys5 s entry _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbNB entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVB entry paid _ _ _ _(proj1 Ce)(YbVA s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YIX entry paid ev v(proj1 Ce)Pay)as(G&_).
set(x:=set_locals(locals s)paid)in Tail.
destruct(Ys5 paid x _ _ _ eq_refl Cp)as(Cx&Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(Ybtg x t ev rec tail hp n ret(YI _ _ _ _ Pay M)Cx Place(YbVA paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct&Bound).
assert(Bit:Ygn s ev rec<=1)by(unfold Ygn;destruct(_&&_)%bool;lia).
assert(Pos:0<w2n(YbVC n))by(unfold YbVC;destruct(bool_decide _);[change(0<2)|change(0<3)];lia).
split;[exact Ct|lia].
Qed.
End QaFa.
Module Q2L.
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
Import QT QN QU QjF QbJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qbn Qw4 Qbb QaAH QE9 Qad QEY Q0A QaFa Q2y.
Lemma Ybti {F} b(s t:state 64 F)rv:95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(push_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->exists u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YbtN s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YbtO in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
Theorem Ybtj {F} b(s t:state 64 F)ev rec tail hp rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaI s ev rec tail ->YjS ev rec tail ->YUd s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")rv),t) ->YbUk s t ev rec tail.
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(Ybti b s t rv Range(proj1 M)O Run)as(u&Call&End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Ys5 s entry _ _ _ eq_refl Ch)as(Ce&We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(Ybth entry u ev rec tail hp _ rv M Ce Place(YbVA s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu&D).
destruct(YbUl u t _ _ _ End Cu)as(Ct&Wt);change(Ygn entry ev rec)with(Ygn s ev rec)in D;split;[exact Ct|lia].
Qed.
End Q2L.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qaj QQ QbL Qab Qw5 QbR Qa3 QfX Qa2j QaA7 QaA6 Qbn Qw4.
Import QRz Qer FrameIterationWork Qa5 QJ.
Import QEY Q9a Q2L QaFU Qas Qa61 QbK QLB.
Theorem Ybtk {F} (s t:state 64 F)b n:mapped s ->empty_word s ->YayZ s ->Ybt9 s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygn s ev rec=1) ->Y7 s ->95<=w2n b<=127 ->YeY s n ->YayI(dec_clock s)t b ->exists m,YeY t m/\m<n.
Proof.
intros M Em Layout Operands Ready Arenas Range Pot(pc&u&z&exn&Run&Handler&End).
destruct(YayF s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaI s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Ys5 s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(YbtR s ev rec tail Arenas(Operands _ _ _ Ch))as(hp&Hp&Cap&Low).
destruct(Ybtj(w2n b)en z ev rec tail hp exn Range eq_refl M Ce Layout(YbVA s en _ _ _ eq_refl(Operands _ _ _ Ch))Hp Cap Low Run)as(Cz&Debit).
change(Ygn en ev rec)with(Ygn s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(YtF _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh5 caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(Ys5 z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yayd inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(Ygn inner ev rec)with(Ygn z ev rec)in Pay.
destruct(Ys5 fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFb.
Module QxG.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4.
Import Qer FrameIterationWork Qa5 QJ.
Import SourceSemantics.
Import QaFX.
Definition YQl e:=match e with opcode_returned b _|opcode_failed b _ _=>YbtX b|_=>false end.
End QxG.
Module QaFc.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QJ Qoa QT QmA QaF0.
Open Scope N_scope.
Definition Ybtl insertion:=fold_left YQ2 Yb0U(Yb0P|+ (strlit "_mpt_insert_node",insertion) |+ (strlit "_mpt_delete_node_body",Ybqj) |+ (strlit "_node_rlp_fill",Ybqk)).
Local Opaque Yb0P Ybqj Ybqk.
Local Transparent Yb0P Ybqj Ybqk.
End QaFc.
Module QaFd.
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
Import Qgt QaH QaM Qa6G Qgn.
Local Opaque evaluate.
Definition Y4G:=If(Cmp asm.Equal(Var Local(strlit "slot"))(Const(n2w 0))) (Assign Local(strlit "result")(Var Local(strlit "r"))) (Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition Y6h:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node"))) (Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))Yb0k).
Example insertion_tail_shape:YT2=Seq Y4G Y6h.
Proof. reflexivity. Qed.
Lemma Ybtm {F} (s t:state 64 F)slot r:Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(Y4G,s)=(None,t) ->forall a,memory t a=if bool_decide(slot<>n2w 0/\a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;unfold Y4G in E;pose proof(branch_guard s _ slot(n2w 0)S)as G.
destruct(bool_decide(slot=n2w 0))eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(Yrb _ _ _ _ G)in E.
rewrite(YMc _ _ _ _ _ R E);intro a;destruct(bool_decide _)eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0)by(intro U;subst;discriminate Test).
rewrite(Ym2 _ _ _ _ G)in E.
destruct(YbS s t(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_&Hit&Rest);intro a;destruct(bool_decide(slot<>n2w 0/\ a=slot))eqn:A.
+apply bool_decide_spec in A;destruct A as[_ ->];exact Hit.
+apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0/\ a=slot)=true)by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma Ybtn {F} (s t:state 64 F):evaluate(Y6h,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Yqz _ _ _ _ E)as(u&A&Tail);destruct(Yqz _ _ _ _ Tail)as(v&B&C).
unfold Yb0k in C;repeat match goal with|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;destruct(eval _ _)in H;[|discriminate H];destruct(is_valid_value _ _ _ _)in H;[injection H as<-|discriminate H]end;reflexivity.
Qed.
Theorem Ybto {F} (s t:state 64 F)slot r:Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(YT2,s)=(None,t) ->forall a,memory t a=if bool_decide(slot<>n2w 0/\ a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(Yqz _ _ _ _ E)as(u&A&B).
rewrite(Ybtn _ _ B);exact(Ybtm s u slot r S R A).
Qed.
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
Import Qgt QaM Qa6F.
Import asm.
Import Qa6J.
Local Opaque evaluate.
Definition Ybtp addr delta:prog 64:=Seq(Assign Local(strlit "r")(Var Local(strlit "node"))) (Seq(Assign Local(strlit "next_node")(panLang.Load One addr)) (Seq(Assign Local(strlit "next_slot")addr)(Yb0g delta))).
Definition child_address branch:exp 64:=if branch:bool then Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:Yb0x=Ybtp(child_address false)(Var Local(strlit "pl")) /\ Yb0y=Ybtp(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma Ybtq {F} (s:state 64 F)addr v:eval s(panLang.Load One addr)=Some v ->exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w/\v=ValWord w.
Proof.
cbn[eval];destruct(eval s addr)as[[[p]| |]|]eqn:A;destruct(is_wf_shape _ _)eqn:Sh;try discriminate.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p)as[w]eqn:M;intros[= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F)key e:evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros[= <-];eauto|discriminate].
Qed.
Lemma Ybtr {F} (s:state 64 F)branch v:eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn[child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition Ybts {F} (s:state 64 F):=exists slot child,Ya s(strlit "next_slot")slot/\Ya s(strlit "next_node")child/\memory s slot=panSem.Word child.
Theorem Ybtt {F} branch delta(s t:state 64 F)node:Ya s(strlit "node")node ->evaluate(Ybtp(child_address branch)delta,s)=(None,t) ->memory t=memory s/\Ya t(strlit "r")node/\Ybts t.
Proof.
intros Node E;destruct(Yqz _ _ _ _ E)as(u&Save&Body).
destruct(Yqz _ _ _ _ Body)as(v&Fetch&Tail).
destruct(Yqz _ _ _ _ Tail)as(z&Slot&Advance).
destruct(Yqz _ _ _ _ Advance)as(y&Level&Go).
destruct(assigned_value _ _ _ _ Go)as(gv&_& ->);destruct(assigned_value _ _ _ _ Level)as(lv&_& ->).
destruct(assigned_value _ _ _ _ Slot)as(sv&Address& ->).
destruct(assigned_value _ _ _ _ Fetch)as(cv&Read& ->).
destruct(Ybtq _ _ _ Read)as(p&w&At&M& ->).
rewrite Ybtr,At in Address;injection Address as<-.
rewrite(YMc _ _ _ _ _ Node Save)in*.
split;[reflexivity|];split.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold Ya;cbn[set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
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
Import Qgt QaM.
Import asm.
Import QaFd.
Local Opaque evaluate.
Import QaFe.
Definition cursor_link {F} (s:state 64 F):=exists slot node,Ya s(strlit "slot")slot/\ Ya s(strlit "node")node/\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma Ybtu {F} (s t:state 64 F)slot child:Ya s(strlit "next_slot")slot ->Ya s(strlit "next_node")child ->evaluate(Y6h,s)=(None,t) ->Ya t(strlit "slot")slot/\Ya t(strlit "node")child.
Proof.
intros S N E;destruct(Yqz _ _ _ _ E)as(u&A&Tail).
destruct(Yqz _ _ _ _ Tail)as(v&B&C).
destruct(assigned_value _ _ _ _ C)as(lv&_& ->).
rewrite(YMc _ _ _ _ _ N A)in*.
assert(Su:Ya(set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(YMc _ _ _ _ _ Su B).
unfold Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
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
Import panSem panProps.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Import QaO.
Import asm.
Import Qa6J.
Local Opaque evaluate.
Import QaFe Qrn QaB Qnt.
Definition Ybtv {F} (s t:state 64 F)node:=inactive(strlit "go")t \/ (memory t=memory s/\Ya t(strlit "r")node/\Ybts t).
Definition Ybtw {F} p:=forall(s t:state 64 F)node,code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->Ybtv s t node.
Definition Ybtx k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma Ybty {F} p:framed(strlit "go")p=true ->@Ybtw F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,Ya in*;rewrite(Ybf _ _ Q s t None E I);exact Off.
Qed.
Lemma Ybtz {F} g a b:@Ybtw F a ->@Ybtw F b ->@Ybtw F(If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma Ybu0 {F} k v(s z u:state 64 F)node:Ybtx k ->memory z=memory s ->Ybtv(set_var k v(set_locals(locals s)z))u node ->Ybtv s(YcU s u k)node.
Proof.
intros(_&G&R&P&W)M[Off|(Heap&Saved&p&w&Ps&Ws&Cell)].
- left;eapply Ycw;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(Ycw _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(Ycw _ _ _ _ _ P Ps)|split;[exact(Ycw _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma Ybu1 {F} k v p(s z u:state 64 F)node:Ybtx k ->@Ybtw F p ->code z=Yi ->memory z=memory s ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->Ybtv s(YcU s u k)node.
Proof.
intros T P C M N Off E;apply(Ybu0 k v s z u node T M);apply(P(set_var k v(set_locals(locals s)z))u node C);[| |exact E];destruct T as(D&G&_);unfold inactive,Ya in*;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ybu2 {F} k sh e p:Ybtx k ->@Ybtw F p ->@Ybtw F(Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(Ybu1 k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma Ybu3 {F} k sh f args p:Ybtx k ->YaEy f=true ->@Ybtw F p -> @Ybtw F(DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&L&Run&Body& ->).
rewrite C in L;pose proof(YPi _ Read vs pc ls rt L(set_locals ls(dec_clock s))z _ C Run)as M.
apply(Ybu1 k v p s z u node T B(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) (f_equal fst M)N Off Body).
Qed.
Theorem Ybu4 {F}:@Ybtw F Yb0v/\@Ybtw F Yb0w.
Proof.
split.
all:repeat first[solve[apply Ybty;reflexivity]|apply Ybtz|apply Ybu2;[repeat split;discriminate|]|apply Ybu3;[repeat split;discriminate|vm_compute;reflexivity|]|solve[intros s t node C N Off E;right;exact(Ybtt false(Var Local(strlit "pl"))s t node N E)]|solve[intros s t node C N Off E;right;exact(Ybtt true(panLang.Const(n2w 1))s t node N E)]].
Qed.
End QaFg.
Module QaFh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QU QN.
Open Scope N_scope.
Import Ast.
Import QT Qaz Qa3D.
Import list.
Import Qam.
Local Opaque evaluate Yi.
Import QaR Qa6 QaH QFT.
Definition Ybu5(node a:word 64):Prop:=a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/a=(node+n2w 24)%w.
Lemma Ybu6 {F} (s t:state 64 F)node i:Ya s(strlit "nd")node ->evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->forall a,memory t a=if bool_decide(a=(node+n2w i)%w)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd E;destruct(YbS s t _(panLang.Const(n2w 0))_(n2w 0) (Ybh _ _ _ _ Nd)eq_refl E)as(_&Hit&Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w))eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem Ybu7 {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YYj,s)=(None,t) ->forall a,memory t a=if bool_decide(Ybu5 node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbM _ _ _ _ _ E I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcY _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(z&C&End).
destruct(Ybi3 entry x node 8 Nd A)as(Nx&M1).
destruct(Ybi3 x y node 16 Nx B)as(Ny&M2).
destruct(Ybi3 y z node 24 Ny C)as(_&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
intro a;change(memory z a=if bool_decide(Ybu5 node a)then panSem.Word(n2w 0)else memory s a);rewrite(Ybu6 y z node 24 Ny C a),(Ybu6 x y node 16 Nx B a),(Ybu6 entry x node 8 Nd A a).
unfold Ybu5;repeat match goal with|-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P)eqn:? end;try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;tauto.
Qed.
End QaFh.
Module QaFi.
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
Import Qgt Qa6F QaO Qgn.
Import asm.
Local Opaque evaluate.
Import QaFe QaB Qnt QaFg QaFh QFT Q0y.
Definition Ybu8 {F} (s t:state 64 F)node:=inactive(strlit "go")t \/ ((forall a,memory t a=if bool_decide(Ybu5 node a)then panSem.Word(n2w 0)else memory s a) /\ Ya t(strlit "r")node/\Ybts t).
Theorem Ybu9 {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(Yq5,s)=(None,t) ->Ybu8 s t node.
Proof.
intros Code N Off E;let p:=eval hnf in Yq5 in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrb _ _ _ _ Guard)in E;left;unfold inactive,Ya in*;lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(Ybf(strlit "go")cmd eq_refl s t None E I)end;exact Off.
- rewrite(Ym2 _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&_&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Yqz _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIu _ _ entry u Code Check)as ->;destruct(Yqz _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybi4 entry z node Code En Inval)as[Loc _].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:Ybtv z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@Ybtw F cmd)end.
{ apply Ybtz;[apply Ybty;reflexivity|apply Ybtz;[exact(proj1 Ybu4)|exact(proj2 Ybu4)]]. }
exact(B z fin node(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code)Nz Offz Choose). }
destruct Arm as[Stop|(Mem&R&p&w&P&W&Cell)].
+left;eapply Ycw;[discriminate|exact Stop].
+right;split.
*intro a;change(memory fin a=if bool_decide(Ybu5 node a)then panSem.Word(n2w 0)else memory s a);rewrite Mem;exact(Ybu7 entry z node Code En Inval a).
*split;[eapply Ycw;[discriminate|exact R]|exists p,w;split;[eapply Ycw;[discriminate|exact P]|split;[eapply Ycw;[discriminate|exact W]|exact Cell]]].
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
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import Qgt Qa6G QaO.
Import asm.
Import QaFd.
Local Opaque evaluate.
Import QaFe QaFf QaFh.
Definition YbuA {F} (s:state 64 F):=cursor_link s \/Ya s(strlit "node")(n2w 0).
Definition YbuB(slot node a:word 64):=Ybu5 node a/\ ~(slot<>n2w 0/\ a=slot).
Lemma YbuC {F} (s v t:state 64 F)node slot: (slot<>n2w 0 ->memory s slot=panSem.Word node) -> (forall a,memory v a=if bool_decide(Ybu5 node a)then panSem.Word(n2w 0)else memory s a) ->Ya v(strlit "slot")slot ->Ya v(strlit "r")node ->Ybts v ->evaluate(YT2,v)=(None,t) ->YbuA t/\ forall a,memory t a=if bool_decide(YbuB slot node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Link Cached S R(p&child&Ps&Cs&Read)Tail.
pose proof(Ybto v t slot node S R Tail)as Write.
assert(Final:forall a,memory t a=if bool_decide(YbuB slot node a)then panSem.Word(n2w 0)else memory s a).
{ intro a;rewrite Write,Cached;unfold YbuB.
destruct(bool_decide(slot<>n2w 0/\a=slot))eqn:Hit;destruct(bool_decide(Ybu5 node a))eqn:Cache;destruct(bool_decide(Ybu5 node a/\ ~(slot<>n2w 0/\ a=slot)))eqn:Both;try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;try tauto;destruct Hit as[N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(Yqz _ _ _ _ Tail)as(u&Parent&Rotate).
assert(U:Ya u(strlit "next_slot")p/\Ya u(strlit "next_node")child).
{ unfold Ya;rewrite(Ybf(strlit "next_slot")Y4G eq_refl v u None Parent I),(Ybf(strlit "next_node")Y4G eq_refl v u None Parent I);auto. }
destruct(Ybtu u t p child(proj1 U)(proj2 U)Rotate)as[P C].
destruct(decide(child=n2w 0))as[->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p)in Read;destruct(bool_decide(Ybu5 node p))eqn:Cl;[injection Read as<-;contradiction|].
rewrite Final;destruct(bool_decide(YbuB slot node p))eqn:H;[|exact Read].
apply bool_decide_spec in H as[H _];apply(proj2(bool_decide_spec _))in H;congruence.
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
Import panSem panProps.
Import Ast.
Import QN QT QmA QU QJ.
Open Scope N_scope.
Import Qgt Qa6G Qa6F QaO Qgn.
Import asm.
Local Opaque evaluate.
Import QaFe QaB Qnt Q0y QaFi QaFj.
Definition YbuD {F} (s t:state 64 F):=inactive(strlit "go")t \/ (YbuA t/\exists node slot,Ya s(strlit "node")node/\Ya s(strlit "slot")slot/\ forall a,memory t a=if bool_decide(YbuB slot node a)then panSem.Word(n2w 0)else memory s a).
Definition YbuE {F} p:=forall(s t:state 64 F),code s=Yi ->YbuA s ->evaluate(p,s)=(None,t) ->YbuD s t.
Definition YbuF k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma YbuG {F} k val(s:state 64 F):YbuF k ->YbuA s ->YbuA(set_var k val s).
Proof.
intros(Dn&Ds&Dg) [(slot&node&S&N&Old)|Z];[left;exists slot,node|right];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma YbuH {F} k(s t:state 64 F):YbuF k ->YbuA t ->YbuA(YcU s t k).
Proof.
intros(Dn&Ds&_) [(slot&node&S&N&Old)|Z];[left;exists slot,node;split;[eapply Ycw;eassumption|split;[eapply Ycw;eassumption|exact Old]]|right;eapply Ycw;eassumption].
Qed.
Lemma YbuI {F} k sh e p:YbuF k ->@YbuE F p ->@YbuE F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(YdV _ _ _ _ _ _ E)as(v&z&_&Body& ->).
destruct(B(set_var k v s)z C(YbuG k v s Temp Cur)Body)as[Off|(Link&node&slot&N&S&Data)].
- left;eapply Ycw;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(YbuH k s z Temp Link)|exists node,slot].
destruct Temp as(Dn&Ds&_);unfold Ya in*;cbn[set_var set_locals locals]in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _)in*;intuition congruence.
Qed.
Lemma YbuJ {F} (s t:state 64 F):Ya s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->evaluate(Yq5,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in Yq5 in change(evaluate(p,s)=(None,t))in E.
rewrite(Yrb _ _ _ s(branch_guard s _ _(n2w 0)N))in E.
unfold inactive,Ya in*;lazymatch type of E with evaluate(?p,s)=_=>rewrite(Ybf(strlit "go")p eq_refl s t None E I)end;exact Off.
Qed.
Theorem YbuK {F}:@YbuE F Ydw.
Proof.
repeat(apply YbuI;[repeat split;discriminate|]).
intros s t C Cur E;destruct(Yqz _ _ _ _ E)as(u&Reset&Rest).
destruct(Yqz _ _ _ _ Rest)as(v&Choice&Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->YbuD s t).
{ intro V;left;unfold inactive,Ya;rewrite(Ybf(strlit "go")YT2 eq_refl v t None Tail I);exact V. }
destruct Cur as[(slot&node&S&N&Old)|Z].
- assert(Nu:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybu9 entry v node C Nu Off Choice)as[Done|(Mem&R&Child)];[apply Stop,Done|].
assert(Sv:Ya v(strlit "slot")slot).
{ unfold Ya;rewrite(Ybf(strlit "slot")Yq5 eq_refl entry v None Choice I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(YbuC s v t node slot Old Mem Sv R Child Tail)as[Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(YbuJ entry v);[unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End QaFk.
Module QaFl.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QaP.
Open Scope N_scope.
Definition YbuL(m n:Yxe):=forall a,n a=m a \/n a=Word(n2w 0).
Definition occupied(m:Yxe)(a:word 64):N:=if bool_decide(m a=Word(n2w 0))then 0 else 1.
Lemma YbuM:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma YbuN m n a:YbuL m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a)as[->|Z];[reflexivity|rewrite Z,YbuM;apply N.le_0_l].
Qed.
Lemma YbuO m n a:YbuL m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a)as[Eq|Z];[contradiction|].
unfold occupied;rewrite Z,YbuM;destruct(bool_decide(m a=Word(n2w 0)))eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix(size:nat)(m:Yxe):N:=match size with|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k))end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn[occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma YbuP k m n:YbuL m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn[occupied_prefix];apply N.add_le_mono;[exact IHk|apply YbuN,H].
Qed.
Lemma YbuQ k m n:YbuL m n ->forall i,(i<k)%nat ->n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as[|k IH];intros i Bound Diff;[lia|];cbn[occupied_prefix].
destruct(Nat.eq_dec i k)as[->|Ne].
- pose proof(YbuP k m n H);pose proof(YbuO m n _ H Diff);lia.
- specialize(IH i ltac:(lia)Diff);pose proof(YbuN m n(n2w(N.of_nat k))H);lia.
Qed.
Definition YbuR:=occupied_prefix(N.to_nat(dimword 64)).
Lemma YbuS a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End QaFl.
Module QaFm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QmA QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Qnt Q0y QaFj QaFk QaFl.
Local Opaque YbuR.
Definition YbuT {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem YbuU {F} (s t:state 64 F):code s=Yi ->YbuA s ->evaluate(Ydw,dec_clock s)=(None,t) -> ~inactive(strlit "go")t ->YbuA t/\YbuL(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(YbuK(dec_clock s)t Code Link E)as[Stop|(Next&node&slot&_&_&Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(YbuB slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:= |here_insert_prefix:continuing_insert_prefix s s 0|extend_insert_prefix u t k:continuing_insert_prefix s u k ->evaluate(Ydw,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->continuing_insert_prefix s t(k+if bool_decide(YbuT u t)then 1 else 0).
End QaFm.
Module QaFn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QmA QcZ QU QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Qsh.
Definition YbuV:=map strlit["node";"slot";"level";"result";"go"].
Definition YbuW {F} names(s:state 64 F):=forall key,List.In key names ->exists w,Ya s key w.
Fixpoint encode_slots {F} names(s:state 64 F):N:=match names with|[]=>0|key::tail=>Yu0 w2n s key+dimword 64*encode_slots tail s end.
Definition YbuX(names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma YbuY {F} names(s:state 64 F):encode_slots names s<YbuX names.
Proof.
unfold YbuX;induction names as[|a xs IH];[reflexivity|];cbn[List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:Yu0 w2n s a<dimword 64).
{ unfold Yu0;destruct(FLOOKUP(locals s)a)as[[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YbuZ {F} names(s t:state 64 F):YbuW names s ->YbuW names t ->encode_slots names s=encode_slots names t ->forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as[|a xs IH];intros S T E k M;[inversion M|].
destruct(S a(or_introl eq_refl))as(v&V);destruct(T a(or_introl eq_refl))as(w&W).
cbn[encode_slots]in E;rewrite(Yw3 _ _ _ _ V),(Yw3 _ _ _ _ W)in E.
assert(C:encode_slots xs s=encode_slots xs t/\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct C as[Tail Word];destruct M as[<-|Inside].
- unfold Ya in V,W;rewrite V,W;apply(f_equal(@n2w 64))in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma Ybua {F} names(s t:state 64 F):YbuW names s ->evaluate(Ydw,s)=(None,t) ->YbuW names t.
Proof.
intros B E k H;destruct(B k H)as(w&W).
pose proof(YbFQ k Ydw eq_refl s t None E I)as Sh.
unfold YKa in Sh;unfold Ya in*;rewrite W in Sh.
destruct(FLOOKUP(locals t)k)as[[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End QaFn.
Module QaFo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QmA QJ.
Open Scope N_scope.
Import Qgt QaO.
Import asm.
Local Opaque evaluate.
Import QaFn QaB QYC.
Definition writable(names:list mlstring)k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names(p:prog 64):bool:=match p with|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b|Seq a b|If _ a b=>writes_locals names a&&writes_locals names b|Assign Local k _|panLang.Call(Some(Some(Local,k),None))_ _=>writable names k|panLang.Call(Some(None,None))_ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Definition Ybub {F} names(s t:state 64 F):=forall k,~List.In k names ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma Ybuc {F} names key(s z u:state 64 F)v:Ybub(key::names)(set_var key v(set_locals(locals s)z))u ->Ybub names s(YcU s u key).
Proof.
intros H k D;destruct(decide(k=key))as[->|Dif].
- unfold YcU;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(Yb0b s u key k ltac:(congruence)),H by(cbn;intuition congruence).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ybud names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as(v&Inside&Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem Ybue {F} p:forall names,writes_locals names p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->Ybub names s t.
Proof.
induction p;intros names Q st fin E;cbn[writes_locals]in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(Ybf k cmd eq_refl initial last None E I)end].
- destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Run& ->).
eapply(Ybuc names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(Ybf k(Assign Local m e)_ st fin None E I).
cbn[framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(Ybud names k m Q D Eq).
- destruct(Yqz _ _ _ _ E)as(u&A&B);apply andb_true_iff in Q as[Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(Ybf k cmd _ a b None E I)end;cbn[framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(Ybud names k key Q D Eq).
- destruct(Yhl _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&_&_&_&Run& ->).
exact(Ybuc names m st z u val(IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals YbuV Ydw=true.
Proof. reflexivity. Qed.
Lemma Ybug {F} (s t:state 64 F):evaluate(Ydw,s)=(None,t) ->Ybub YbuV s t.
Proof. apply(Ybue Ydw YbuV row_writes_checked). Qed.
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
Import QN QT QJ.
Open Scope N_scope.
Import Qgt Qaz.
Import asm.
Local Opaque evaluate.
Import QFT Q0y Qam Qab Qaj QcY.
Definition Ybuh {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition Ybui {F} (s:state 64 F):=Ybuh(Qab.Yl s).
Definition Ybuj {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->Ybui t=Ybui s.
Local Opaque Yi.
Definition Ybuk f:=bool_decide(f=strlit "min").
Lemma Ybul {F} allow f ps p sh: @Ya8h F _(@Ybuh F)allow ->FLOOKUP Yi f=Some(ps,(p,sh)) ->Qaj.Ymo allow p=true ->@Ya8g F _(@Ybuh F)f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with(if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as<- _ _;exact(YDy(@Ybuh F)allow Env p Q).
Qed.
Lemma Ybum {F}:@Ya8h F _(@Ybuh F)Ybuk.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(Ybul no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_min)One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma Ybun {F}:@Ya8g F _(@Ybuh F)(strlit "common_prefix_length").
Proof.
refine(Ybul Ybuk _[(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (Yh guestFn_common_prefix_length)One Ybum _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma Ybuo {F} p:Qaj.Ymo no_reads p=true ->@Ybuj F p.
Proof. intros Q s t Code E;exact(YDy(@Ybuh F)no_reads(fun _ X=>False_rect _(Bool.diff_false_true X))_ Q s t None Code E). Qed.
Lemma Ybup {F} a b:@Ybuj F(panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[p]| |]|],(eval s b)as[v|];try discriminate E.
destruct(mem_stores _ _ _ _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Lemma Ybuq {F} p q:@Ybuj F p ->@Ybuj F q ->@Ybuj F(Seq p q).
Proof.
intros P Q s t C E;destruct(Yqz _ _ _ _ E)as(u&A&B).
exact(eq_trans(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)B)(P s u C A)).
Qed.
Lemma Ybur {F} g p q:@Ybuj F p ->@Ybuj F q ->@Ybuj F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma Ybus {F}:@Ybuj F YYj.
Proof.
intros s t Code E;destruct(YbM _ _ _ _ _ E I)as(vs&b&ls&rt&val&u&_&Look&Run&_& ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as<- _ _;destruct(YcY _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(z&C&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(Ybui z=Ybui s).
rewrite(Ybup _ _ y z(eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code))C).
rewrite(Ybup _ _ x y(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)B).
exact(Ybup _ _(set_locals ls(dec_clock s))x Code A).
Qed.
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
Import QN QT QmA QU QJ.
Open Scope N_scope.
Import Qgt Qa6G Qa6F QaO.
Import asm.
Import QaFd.
Local Opaque evaluate.
Import QaFe QaB Qnt Q0y Qab QaFp.
Local Opaque Yi evaluate.
Definition Ybut {F} p:=forall(s t:state 64 F),code s=Yi ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Ybui t=Ybui s.
Lemma Ybuu {F} p:@Ybuj F p ->@Ybut F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma Ybuv {F} p:framed(strlit "go")p=true ->@Ybut F p.
Proof. intros Q s t C Off E;left;unfold inactive,Ya in*;rewrite(Ybf _ _ Q s t None E I);exact Off. Qed.
Lemma Ybuw {F} g p q:@Ybut F p ->@Ybut F q ->@Ybut F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma Ybux {F} p q:framed(strlit "go")p=true ->@Ybuj F p ->@Ybut F q ->@Ybut F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(Yqz _ _ _ _ E)as(u&A&B).
assert(U:inactive(strlit "go")u)by(unfold inactive,Ya;rewrite(Ybf _ _ G s u None A I);exact Off).
destruct(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)U B)as[Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma Ybuy {F} k sh e p:k<>strlit "go" ->@Ybut F p ->@Ybut F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Run& ->).
assert(U:inactive(strlit "go")(set_var k v s))by(unfold inactive,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P(set_var k v s)u C U Run)as[Stop|Same];[left;eapply Ycw;eassumption|right;exact Same].
Qed.
Lemma Ybuz {F} k sh f args p:k<>strlit "go" ->@Ya8g F _(@Ybuh F)f -> @Ybut F p ->@Ybut F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&Look&Run&Body& ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Same.
set(entry:=set_var k v(set_locals(locals s)z))in*.
assert(U:inactive(strlit "go")entry)by(unfold inactive,Ya,entry in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)U Body)as[Z|Pass].
- left;eapply Ycw;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma Ybv0 {F} g args:@Ybuj F(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip).
Proof. intros s t C E;rewrite(YIu g args s t C E);reflexivity. Qed.
Theorem Ybv1 {F}:@Ybut F Yq5.
Proof.
repeat first[solve[apply Ybuv;reflexivity]|solve[apply Ybuu,Ybuo;reflexivity]|apply Ybuw|apply Ybuy;[discriminate|]|apply Ybuz;[discriminate|exact Ybun|]|apply Ybux;[reflexivity|first[apply Ybv0|apply Ybus]|]].
Qed.
Lemma Ybv2 {F}:@Ybuj F YT2.
Proof. rewrite insertion_tail_shape;apply Ybuq;[apply Ybur;[apply Ybuo;reflexivity|apply Ybup]|apply Ybuo;reflexivity]. Qed.
Definition Ybv3 {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Ybui t=Ybui s.
Lemma Ybv4 {F} k sh e p:k<>strlit "go" ->@Ybv3 F p ->@Ybv3 F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Body& ->).
destruct(P(set_var k v s)u C Body)as[Off|Same];[left;eapply Ycw;eassumption|right;exact Same].
Qed.
Theorem Ybv5 {F}:@Ybv3 F Ydw.
Proof.
repeat(apply Ybv4;[discriminate|]);intros s t C E;destruct(Yqz _ _ _ _ E)as(u&Reset&Rest).
destruct(Yqz _ _ _ _ Rest)as(v&Choose&Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybv1 entry v C Off Choose)as[V|Same].
- left;unfold inactive,Ya;rewrite(Ybf(strlit "go")YT2 eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(Ybv2 v t(eq_trans(evaluate_code_invariant _ _ _ _ Choose)C)Tail)Same).
Qed.
End QaFq.
Module QaFr.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaR.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Ybv6 {F} p(s u t:state 64 F)r:clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t(clock s-clock u)(conj Next Done))as Extra.
replace(clock u+(clock s-clock u))with(clock s)in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal(@clock 64 F)Eq)as C;cbn[clock set_clock]in C;lia.
Qed.
Theorem Ybv7 {F} g b(s u t:state 64 F)body_result r:Yan g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->YkU body_result=true ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold Yan in Guard.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as[Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body)as Smaller;cbn[clock dec_clock set_clock]in Smaller.
apply(Ybv6(While g b)s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b))in Run;cbn[evaluate_body]in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as[result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End QaFr.
Module QaFs.
Import Base Classical.
Import panLang.
Import panSem.
Import QaA QaFr.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop) (phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=terminal \/exists u h,valid u/\clock u<clock s/\phase u<=phase s/\ (phase u=phase s ->environment u=environment s) /\ evaluate(p,u)=(r,t) /\source_work charge p u=Some h/\ k<=edge+h.
Definition Ybv8(s:state 64 F):=phase s*size+index s.
Lemma Ybv9 s u:valid s ->valid u ->Ybv8 s=Ybv8 u ->phase s=phase u/\index s=index u.
Proof.
intros S U;unfold Ybv8;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy(phase s)(phase u))as[L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first[assert((phase s+1)*size<=phase u*size)by(apply N.mul_le_mono_r;lia)|assert((phase u+1)*size<=phase s*size)by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem YbvA s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->exists path:list N,NoDup path/\(forall id,In id path ->exists u,valid u/\id=Ybv8 u/\ clock u<=f/\phase u<=phase st/\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\ j<=terminal+edge*N.of_nat(length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros st j<- V E W;destruct(advance st r t j V E Done W)as[Stop|(u&h&Vu&Lt&Le&Env&EU&WU&Paid)].
- exists[];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH(clock u)Lt u h eq_refl Vu EU WU)as(xs&ND&Seen&Cost).
exists(Ybv8 st::xs);split.
+constructor;[|exact ND];intro In0;destruct(Seen _ In0)as(z&Vz&Id&Cl&Ph&Same&EZ).
destruct(Ybv9 st z V Vz Id)as[P K].
apply(Ybv6 p st z t r ltac:(lia)E EZ Done).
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
apply in_map_iff;exists(N.to_nat(Ybv8 u));split;[apply N2Nat.id|apply in_seq].
assert(Ybv8 u<cap)by(unfold Ybv8,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl)as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End QaFs.
Module QaFt.
Import Base.
Import panLang.
Import panSem.
Import Qa07 QaA.
Import List.
Import ListNotations.
Open Scope N_scope.
Import words.
Import panProps.
Import QaR Qbu QQ QbY QaFs.
Theorem YbvB {F X} charge g b(valid:state 64 F->Prop) (phase index:state 64 F->N)(env:state 64 F->X)size price: @Yb9 F charge b price ->(forall s,valid s ->mapped s) -> (forall s,valid s ->index s<size) -> (forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) -> (forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->YkU r=true -> (valid u/\phase u<=phase s/\(phase u=phase s ->env u=env s)) \/Yan g u=false) ->forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->source_work charge(While g b)s=Some k ->k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(YbvA(While g b)charge valid phase index env size(guard+(guard+price)) (guard+price)Index Restore); [|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;unfold guard;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[left;injection W as<-;unfold guard;lia|].
destruct(clock s=?0)eqn:Z;[left;injection W as<-;unfold guard;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD charge b(dec_clock s))as[j J].
pose proof(cost(dec_clock s)_ _ _(Map s small)B nt J)as cap.
rewrite<-YaW,J in W.
destruct(YkU res)eqn:R.
2:{ left;injection W as<-;unfold guard;lia. }
assert(tail:evaluate(While g b,u)=(out,st))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaD charge(While g b)u)as[a A];rewrite A in W;injection W as<-.
destruct(Step s res u small ltac:(lia)B R)as[(U&Le&Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B)as Less.
cbn[clock dec_clock set_clock]in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite YaW in A;cbn[work_layer]in A;rewrite stop in A;injection A as<-;left;unfold guard;lia. }
unfold guard in*;nia.
Qed.
End QaFt.
Module QaFu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QmA QQ QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Q0y QaFj QaFm QaFl QaFo QaFn QaFp Qab Qko Qdf Qmu QaR.
Import FunctionalExtensionality.
Definition YbvC {F} (entry s:state 64 F):=mapped s/\YbuA s/\ YbuW YbuV s/\Ybub YbuV entry s.
Definition YbvD {F} (s:state 64 F):=(memory s,Ybui s).
Lemma YbvE {F} (entry s u:state 64 F):YbvC entry s ->YbvC entry u ->encode_slots YbuV s=encode_slots YbuV u ->YbvD s=YbvD u ->set_clock(clock s)u=s.
Proof.
intros(_&_&Ws&Fs) (_&_&Wu&Fu)Bank[=Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key YbuV))as[In0|Out].
- symmetry;exact(YbuZ YbuV s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in*;subst;reflexivity.
Qed.
Definition YbvF:=1+(1+dimword 64)*YbuX YbuV.
Definition YbvG:=4+(4+Ym9 Ydw YaDz)*YbvF.
Lemma YbvH {F} (s t:state 64 F):evaluate(Ydw,s)<>(Some panSem.Continue,t).
Proof. exact(Qko.YEU Ydw eq_refl s t). Qed.
Local Opaque YbuR YbuX encode_slots Ydw Ym9.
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
Import QT Qb5 QJ Qap.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Q0y QaFm Qab QaR.
Import FunctionalExtensionality.
Import QaFu Qa6R.
Definition YbvI:=declaration_work Yb1e(1+YbvG+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque YbvG.
End QaFv.
Module QaFw.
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
Import QJ Qf1 QbQ QaFc QaFv.
Definition YbvJ:=Eval vm_compute in match YaN(Ybtl YbvI)(strlit "mpt_set")with Some n=>n|None=>0 end.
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
Import QT QU QN Qax QAK Qej QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qbc Qao Qbb Qgv Qem Qn4 QpY QdG QdP QaB4 QaDi Q6H Qow.
Theorem YbvK {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydt s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->YdT s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y5y in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yj8 cap stride/\ Ykk cap stride).
{ unfold Yj8,Ykk;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacL entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYW entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac4 entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac2 in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
intros cell Below.
pose proof(YZP pre tab heap ns ord pos size stride(2*cap)next Lz ltac:(lia))as Lp.
transitivity(memory pre cell).
- exact(YbcL pre fin tab next size stride heap ns ord pos(2*cap)value ret Cp Tp(YaT _ _ _)Vp Lp Tail cell(or_introl Below)).
- exact(Ybje entry z tab heap cap stride next _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell Below).
Qed.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QN QT Qa6 Qbc Qao Qbb Qgv QyN QdP.
Import Q6y.
Import alignment.
Import Parameters.
Import QFf QaCY QaFx QaB5.
Theorem YbvL {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbYX entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call)as(ns&ord&stop& -> &_&_&_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(YbcS pre fin tab heap ns ord(pos+n2w 1)%w size stride(2*cap)(next+n2w 1)%w next n p d ret(conj Layout Next)BI ltac:(lia)ltac:(lia)ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(or_introl Apart)).
- exact(YbvK entry z tab heap next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call cell Apart).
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
Import QT QU QN Qax Qej QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qr7 Qa6 Qbc Qao Qbb Qgv Qem Qn4 QpY QaK QdG QdP QaB4 QaDi Qow QDi QaCC QSu.
Theorem YbvM {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdT s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\(exists ns ord,YmQ tab ns ord(2*cap) /\Yao t tab 40 ns) /\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5t,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yj8 cap stride/\ Ykk cap stride).
{ unfold Yj8,Ykk;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacL entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYW entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac4 entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac2 in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbbW pre fin tab ns idx bit ret Tp(YaT _ _ _)Bp Ns Tail)as(Id&Domains&Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|split].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+pose proof(YbW2 pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (Ydv pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaT _ _ _)Bp Tail)as(_&_&Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell Below;transitivity(memory pre cell).
+change(memory fin cell=memory pre cell);rewrite Writes,YVl;[reflexivity|].
exact(proj1(YbcJ tab ns ord(2*cap)idx idx cell Range ltac:(lia)ltac:(lia) (or_introl Below))).
+exact(Ybje entry z tab heap cap stride idx _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell Below).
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
Import QT QU QN Qax QQ Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qr7 Qa6 Qbc Qao Qbb Qgv QyN QdP.
Import Q6y QFf QaCX QaFz QaCY QBI Qaa.
Theorem YbvN {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypm,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Ypm with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvd)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbvM entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns&ord&Range&Ns) &Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeX 40)=Some(ValWord ns))by(exact(Ydv pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(YbcR pre fin tab ns ord(2*cap)ni nl n p ret cell Range(or_introl Apart)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaT _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- exact(Frame cell Apart).
Qed.
Theorem YbvO {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change Ykg with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypm)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y7D entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(YbvN pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell Apart).
- exact(YbcM entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call cell(or_introl Apart)).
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
Import QT QU QN QQ Qgx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qr7 Qa6 Qao Qbb Qgv Qem QyN QdP.
Import Q6y QkY QdG.
Import alignment.
Import Parameters.
Import QaBc Q8m QmP QaBZ QAh Qab QaBg QmD QFf QaCZ QaFy QaG0.
Theorem YbvP {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdT s tab keys nodes order pos size stride cap ->YDP s tab nodes order root(n2w size)pos cap live tag ->Ydt s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YAQ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLJ s nodes live tag stored bits ->YQR s nodes live tag stored bits ->Yc5 s key d=Some side ->Yc5 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored leaf)q) ->lookup_path(YuD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaP s t Ykg nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydv s tab 40 nodes T ND NV)(Ydv s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(Yl t)cell=memory(Yl s)cell);rewrite<-Final,<-Fr.
assert(Hpu:Yn u heap)by(change(Yn(Yl u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
destruct(N.lt_trichotomy(w2n next)cap)as[Free|[Edge|Full]].
- exact(YbcT u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia) (Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail cell(or_introl Apart)).
- exact(YbvO u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min Edge(Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail cell Apart).
- exact(YbvL u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min(conj Full Room)BN BP Mu Tu Du Vu I P Tail cell Apart).
Qed.
End QaG1.
Module Q4r.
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
Import QT QU QN Qax QQ Qib Qgx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad Qa1 QN QT Qr7 Qa6 Qbc Qao Qbb Qgv Qem QeL QaK QdP.
Import Q6y QdG.
Import alignment.
Import Parameters.
Import Q8m QaBZ QPx QmD QaC3 QNL QQd Qab QaC8 QaC9 QUO QrI QxM QeL Q7O QgH QaCY QaG1.
Theorem YbvQ {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdT s tab keys nodes order pos size stride cap ->Yvz s tab nodes order root size pos cap live tag stored ->Ydt s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YAQ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->size=20 \/size=52 ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Ypd=Some(ValWord(stored leaf)) ->lookup_path(YuD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbL s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell Apart;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(YbcQ pre fin tab nodes order cap leaf value ret cell Range(or_introl Apart)ltac:(pose proof(Before leaf Live);lia)).
+apply(Ydv pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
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
intros cell Apart;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(YbvP pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New cell Apart).
Qed.
Theorem YbvR {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret:Yws s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YAQ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Low Lim Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbS entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXM entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ynf=Some(ValWord(n2w 0))).
{ cbn[Ynf eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Ypd=Some(ValWord(stored leaf))).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell Apart;change(memory last cell=memory(Yl s)cell);rewrite<-F0.
apply(YbvQ st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdT(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbR s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydt(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yn(Yl st0)heap);rewrite F0;exact Hp.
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
- change(lookup_path(YuD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Apart.
Qed.
End Q4r.
Module QaG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhI Qc8 QsY Qvi Qy3 QCs Qaz QJ QU.
Open Scope N_scope.
Definition YbvS:=indexed_address(strlit "al_addrs")YvE 8.
Example address_key_syntax:access_key=panLang.Load One YbvS.
Proof. reflexivity. Qed.
Lemma YbvT {F} (s t:state 64 F):evaluate(Y6E access_key,s)=(None,t) ->exists array index key,Ya s(strlit "al_addrs")array/\Ya s YvE index/\ memory s(YgW array index 8)=panSem.Word key/\ eval s access_key=Some(ValWord key).
Proof.
intro E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "aa");access_key;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "aa")))in Args;[|discriminate].
destruct(eval s access_key)as[loaded|]eqn:Read in Args;[|discriminate].
rewrite address_key_syntax in Read;destruct(Yhi _ _ _ Read)as(key& ->).
destruct(Yb5F _ _ _ Read)as(p&A&D&Cell).
destruct(Ya7J s(strlit "al_addrs")YvE 8 _ A)as(array&index&B&I&Eq).
injection Eq as ->;exists array,index,key;split;[exact B|split;[exact I|split;[exact Cell|exact Read]]].
Qed.
End QaG2.
Module Q8n.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qaz Qh8 Qae.
Import alignment.
Import Qgx.
Local Opaque Yi guestAst evaluate.
Import Qvi QfC Qy3 QCs Q4r QaG2 QhI.
Lemma YbvU {F}(s t:state 64 F)tab cap keys nodes order pos next key heap:mapped s ->Ya s(strlit "aa")tab ->Ybe3 s tab cap keys nodes order pos next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->eval s access_key=Some(ValWord key) ->w2n key+27<=w2n tab ->evaluate(Y6E access_key,s)=(None,t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Ready&Back&Min&Bound&Count&Occupancy&half&Even)Hp Floor Lim K KeyLow E.
assert(Sep:YAQ tab order cap key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(YbvR en mid tab heap keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
Qed.
Definition YO1 {F}(s:state 64 F)(tab array:word 64) (count:N):=forall j,j<count ->let slot:=YgW array(n2w j)8 in w2n slot+8<=w2n tab/\exists key,memory s slot=panSem.Word key/\w2n key+27<=w2n tab.
Lemma YbvV {F}(s t:state 64 F)tab array count:YO1 s tab array count -> (forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell) ->YO1 t tab array count.
Proof.
intros Before Keep j J;destruct(Before j J)as(Low&key&Value&Range).
split;[exact Low|exists key;rewrite Keep by exact Low;auto].
Qed.
Lemma YbvW {F}(s t:state 64 F)tab array count j:Ya s(strlit "al_addrs")array ->Ya s YvE(n2w j) ->YO1 s tab array count ->j<count ->evaluate(Y6E access_key,s)=(None,t) ->exists key,eval s access_key=Some(ValWord key) /\w2n key+27<=w2n tab.
Proof.
intros A I Bound J Run;destruct(YbvT s t Run)as(a&i&k&Ap&Ip&Mem&K).
unfold Ya in Ap,Ip,A,I;rewrite A in Ap;injection Ap as<-;rewrite I in Ip;injection Ip as<-.
destruct(Bound j J)as(_&key&Value&Low);rewrite Mem in Value;injection Value as<-;exists k;exact(conj K Low).
Qed.
End Q8n.
Module QaG3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qvi QfC QCs Q8n.
Definition YbvX {F} root(start:state 64 F) (tab:word 64):=forall s,reached root start(Y6E access_key)s ->exists heap,Yn s heap/\w2n tab+88<=w2n heap/\ w2n heap<=w2n Yy/\aligned 3 heap.
Definition YbvY {F}(s:state 64 F)tab:=exists array n,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\ YO1 s tab array(w2n(n+n2w 1)%w).
End QaG3.
Module Q98.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qlq QG QcS Qke QaJ Qci QgF QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaJ Qav QY Qae Qy3 QPU QjW Qfa QCs Qvi.
Import alignment.
Definition YbvZ p:=address_mark p||Ybe5 p.
Example access_writers_exclusion:forallb(YaG YbvZ writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example access_init_exclusion:forallb(YaG YbvZ YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybva {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YbvZ p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS YbvZ YjP access_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel YbvZ access_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Theorem Ybvb {F}(start s t:state 64 F)heap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qy3.YR9 s ->reached Qy3.YR9 s(Y6E access_key)t ->Yn t heap ->aligned 3 heap.
Proof.
intros M Base At Visit Hp;destruct(Ybva start t(Y6E access_key)M Base eq_refl(reached_trans _ _ _ _ _ _ At Visit))as(p&Ptr&_&_&A).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-;exact A.
Qed.
Import QaX QbE QwE Qac QP4 QjW QU.
Theorem Ybvc {F}(start s:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YR9 s ->Ya s(strlit "aa")tab ->sourceBase<=w2n tab.
Proof.
intros M Base Site Aa;destruct access_entry_checks as(Route&Slot).
destruct(YeO _ _ _ _ start s Route(proj1 M)Site)as(u&Before&Steps).
pose proof(path_mapped _ _ _ _ M Before)as Mu;pose proof(proj1 Mu)as C.
destruct(Ybva start u Ybcj M Base eq_refl Before)as(hp&Hp&Low&Fit&Al).
rewrite(proj2 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Rest).
destruct(YlU _ _ _ _ _ _ _ _ u v Route C Edge)as(pc&ls&rt&val&z& (vs&A&L&Tick) &B& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as BP LS RT;subst pc ls rt.
lazymatch type of B with evaluate(_,?st)=_=>set(en:=st)in B end.
destruct(YaaI en z hp(n2w 20)(n2w 64)val C Hp Fit eq_refl eq_refl ltac:(vm_compute;reflexivity)B)as(-> &_).
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(installed:=st)in*end.
assert(Ci:code installed=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C)).
change(follows_route Ybe8 Ybe4 installed YR9 s)in Rest.
pose proof(YmY Ybe8 Ybe7 Ybe4 YR9(strlit "aa")installed s(proj2 Route)Slot Ci Rest)as Eq.
unfold Ya in Aa;rewrite Aa in Eq;change(Some(ValWord tab)=Some(ValWord hp))in Eq;injection Eq as<-.
exact Low.
Qed.
End Q98.
Module Q8V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhI Qc8 QZ QaH Qy3 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q8n Qaa Qa6.
Definition Ybvd:=Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[increment YvE(n2w 1);panLang.Const(n2w 8)]] :exp 64.
Definition Ybve:=panLang.Store Ybvd(panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition Ybvf:prog 64:=panLang.Store(Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qak Qdb.
Definition YVo:prog 64:=match find_binding(strlit "al_addrs")Yag with|Some(DecCall _ _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq loop _)))))=>loop|_=>panLang.Skip end.
Lemma Ybvg array j:w2n array+j*8<dimword 64 ->w2n(YgW array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold YgW;rewrite word_mul_n2w;apply Yo;exact Small. Qed.
Lemma Ybvh {F}(s t:state 64 F)tab array j key:YO1 s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->memory t(YgW array(n2w j)8)=panSem.Word key -> (forall cell,cell<>YgW array(n2w j)8 ->memory t cell=memory s cell) ->YO1 t tab array(j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(Ybvg array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia))as(R&k&V&K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(Ybvg array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F)a e dst src w:eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->evaluate(panLang.Store a(panLang.Load One e),s)=(None,t) ->memory t dst=panSem.Word w/\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite A in R.
destruct(eval s(panLang.Load One e))as[v|]eqn:L in R;[|discriminate].
destruct(Yhi s e v L)as(k& ->);pose proof(Ym0 s e src k S L)as Cell;rewrite Mem in Cell;injection Cell as<-.
exact(proj2(YbS s t a _ dst w A L Run)).
Qed.
Lemma Ybvi {F}(s t:state 64 F)tab array be key:Ya s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->evaluate(Ybvf,s)=(None,t) ->YO1 t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Run)as(W&Frame).
assert(Z:YgW array(n2w 0)8=array)by(unfold YgW;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(Ybvh s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma Ybvj {F}(s t:state 64 F)tab array j record key:Ya s(strlit "al_addrs")array ->Ya s YvE(n2w j) ->Ya s(strlit "acc")record ->memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->YO1 s tab array(j+1) ->evaluate(Ybve,s)=(None,t) ->YO1 t tab array(j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s Ybvd=Some(ValWord(YgW array(n2w(j+1))8))).
{ cbn[Ybvd eval extra.OPT_MMAP];rewrite A,(Ybh s _ _ _ I).
unfold YgW;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybh s _ _(n2w 0)Rec)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run)as(W&Keep).
replace(j+2)with((j+1)+1)by lia;apply(Ybvh s t tab array(j+1)key Old ltac:(lia)Low W Keep).
Qed.
End Q8V.
Module QaG4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QZ Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qh8.
Import alignment.
Import QwE.
Local Opaque Yi guestAst evaluate.
Import Qvi QfC Qy3 Q7G Q8n QjW QaG3 Q8V.
Lemma Ybvk {F}(s t:state 64 F)m tab base cell:mapped s ->Ybcn s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YEq=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route Ybdw Y6s s YR9 t ->40<=w2n cell<=w2n m ->memory t cell=memory s cell.
Proof.
intros M Init Aa Ptr Room Path Bounds;destruct Init as(a&keys&ns&ord&A&Low&Ready).
unfold Ya in A;rewrite Aa in A;injection A as<-.
set(p:=n2w(w2n cell-40):word 64).
assert(P:w2n p=w2n cell-40)by(unfold p;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt cell);lia).
assert(Ip:Ybcn s p)by(exists tab,keys,ns,ord;split;[exact Aa|split;[lia|exact Ready]]).
pose proof(Ybdy s t p base tab M Ip Aa Ptr Room Path)as H.
assert(E:(p+n2w 40)%w=cell).
{ unfold p;rewrite word_add_n2w;replace(w2n cell-40+40)with(w2n cell)by lia;apply n2w_w2n. }
unfold Yj in H;rewrite E in H;exact H.
Qed.
Definition Ybvl {F}(s:state 64 F)(tab m:word 64):=exists array n,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\ 40<=w2n array/\w2n array+w2n(n+n2w 1)%w*8<=w2n m/\YO1 s tab array(w2n(n+n2w 1)%w).
Lemma Ybvm:unique_route Ybdw Ybe7 Y6s YR9.
Proof. exact(proj2(proj2(proj2(proj1 access_entry_checks)))). Qed.
Lemma Ybvn {F}(s t:state 64 F)tab m base:mapped s ->Ybcn s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YEq=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route Ybdw Y6s s YR9 t ->Ybvl s tab m ->YbvY t tab.
Proof.
intros M Init Aa Ptr Room Path(array&n&A&Nl&Low&End&Old).
exists array,n;split;[unfold Ya;rewrite(YmY _ _ _ _(strlit "al_addrs")s t Ybvm eq_refl(proj1 M)Path);exact A|split].
- unfold Ya;rewrite(YmY _ _ _ _(strlit "nal")s t Ybvm eq_refl(proj1 M)Path);exact Nl.
- intros j J;destruct(Old j J)as(Geo&k&Cell&Fit);split;[exact Geo|exists k;split;[|exact Fit]].
rewrite(Ybvk s t m tab base _ M Init Aa Ptr Room Path);[exact Cell|rewrite Ybvg by(pose proof(w2n_lt m);lia);lia].
Qed.
End QaG4.
Module QaG5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qaz Qdg Qhn QuW QFf Qh8 Qae.
Import alignment.
Import QaEe QwE.
Local Opaque Yi guestAst evaluate.
Lemma Ybvo {F}(s t:state 64 F)tab keys nodes order:mapped s ->Ya s(strlit "aa")tab ->fresh_layout s tab keys nodes order(n2w 0)20 24 64(n2w 1) ->Yej s tab ->evaluate(warm_sender,s)=(None,t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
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
apply(YbcO en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body).
left;exact Low.
Qed.
Lemma Ybvp {F}(s last:state 64 F)tab:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->follows_route[binding_tail;seq_second;seq_second]Ybcj s Y6s last ->Ya last(strlit "aa")tab/\forall cell,w2n cell+8<=w2n tab ->memory last cell=memory s cell.
Proof.
intros M Hp Base Lim Al Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(YlU _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(YbnB entry z tab val M Hp Lim Body)as Keep.
destruct(YbWX entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>pose proof(Ybvo st t tab keys nodes order(YI _ _ _ _ Body M) (YaT _ _ _) (conj Lay H)Empty E)as End;split;[unfold Ya;rewrite(QaO.Ybf(strlit "aa")warm_sender eq_refl st t _ E Logic.I);apply YaT|intros cell Low;exact(eq_trans(End cell Low)(Keep cell Low))]end.
Qed.
End QaG5.
Module QaG6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN Qa4 QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdx QhC QtE QbE QnV Qh8 Qae.
Import alignment.
Import QwE.
Local Opaque Yi guestAst evaluate.
Import QfC QXL Q98 QaG4 QaG5 Q8V Qac.
Definition Ybvq {F}(start:state 64 F):=forall u m tab,reached QG.entry_call start Yady u ->Ya u(strlit "m")m ->Yn u tab ->w2n m+176<=w2n tab ->Ybvl u tab m.
Theorem Ybvr {F}(start last:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->Ybvq start ->reached QG.entry_call start Y6s last ->Ybcn last m ->Ya last(strlit "m")m ->Ya last(strlit "aa")tab ->Ybvl last tab m.
Proof.
intros M Base Inputs At(a&keys&ns&ord&A&Low&Rest)Msg Aa.
unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(YeO _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MsgU:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(YmY _ _ _ _ _ u last sender_path_checked sender_keeps_message(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps,Site;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Bind.
destruct(Ybva start v Ybcj M Base eq_refl Bind)as(hp&Hp&L&H&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(Ybck,u)=(None,v) |- _=>pose proof E as Put end.
destruct(Ybvp v last hp(YI _ _ _ _ Put Mu)Hp L H Al Tail)as(Known&Frame).
unfold Ya in Known;rewrite Aa in Known;injection Known as<-.
destruct(Ybl _ _ _ _ Put)as(Loc&Gl).
assert(Hu:Yn u tab)by(unfold Yn in*;rewrite Gl in Hp;exact Hp).
rewrite<-(proj1 address_constructor_syntax)in Site.
destruct(Inputs u m tab Site MsgU Hu Low)as(array&n&Ar&Nl&Min&End&Rows).
exists array,n;split;[unfold Ya;rewrite(YmY _ _ _ _(strlit "al_addrs")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Ar|split].
- unfold Ya;rewrite(YmY _ _ _ _(strlit "nal")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Nl.
- split;[exact Min|split;[exact End|]];intros j J;destruct(Rows j J)as(Geo&k&Cell&Fit).
split;[exact Geo|exists k;split;[|exact Fit]];rewrite Frame by exact Geo.
rewrite<-Cell;eapply(YsW u v _ _(m+n2w 56)%w(w2n m+56)Mu(Ybh _ _ _ _ MsgU)); [rewrite Yo by(pose proof(w2n_lt tab);lia);lia|exact Put|rewrite Ybvg by(pose proof(w2n_lt m);lia);lia].
Qed.
End QaG6.
Module Qzo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qkl Qep Qae Qa9y QdA Qad.
Local Opaque evaluate Yi.
Theorem Ybvs {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YML in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS1 st z m 176 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qzo.
Module QaG7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdx QhC QtE QaCi QaZ.
Fixpoint message_field_writes(p:prog 64):bool:=match p with|Seq a b=>message_field_writes a&&message_field_writes b|panLang.Skip=>true|Store(Op asm.Add[Var Local key;Const off])_=>bool_decide(key=strlit "m") && (w2n off<? 176) |_=>false end.
Lemma Ybvt {F} p:message_field_writes p=true ->forall(s t:state 64 F)m,mapped s ->Ya s(strlit "m")m ->w2n m+176<=dimword 64 ->evaluate(p,s)=(None,t) ->locals t=locals s/\globals t=globals s/\ forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell.
Proof.
induction p;try discriminate.
- intros _ s t msg M T Fit E;rewrite evaluate_eqn in E;injection E as<-;auto.
- destruct e;try discriminate.
destruct l as[|x[|y[|bad rest]]];try discriminate;destruct b;try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate.
cbn[message_field_writes];intros Check s t msg M T Fit E;apply Bool.andb_true_iff in Check as[K Bound].
apply bool_decide_spec in K;subst;apply N.ltb_lt in Bound.
destruct(Ybl _ _ _ _ E)as(Loc&Gl);split;[exact Loc|split;[exact Gl|]].
intros cell Low;match type of E with evaluate(Store(Op _[_;Const ?off])_,_)=_=>rewrite<-(n2w_w2n off)in E;eapply(YsW s t _ _(msg+n2w(w2n off))%w(w2n msg)M(Ybh _ _ _ _ T)); [rewrite Yo by lia;lia|exact E|lia]end.
- cbn[message_field_writes];intros Check s t msg M T Fit Run;apply Bool.andb_true_iff in Check as[A B].
destruct(Ya1 _ _ _ _ Run)as(u&First&Second);destruct(IHp1 A s u msg M T Fit First)as(L&G&Prefix).
assert(Tu:Ya u(strlit "m")msg)by(unfold Ya;rewrite L;exact T).
destruct(IHp2 B u t msg(YI _ _ _ _ First M)Tu Fit Second)as(Lt&Gt&Tail).
split;[congruence|split;[congruence|intros cell Low;exact(eq_trans(Tail cell Low)(Prefix cell Low))]].
Qed.
Example installed_message_fields:message_field_writes Ybdu=true.
Proof. reflexivity. Qed.
End QaG7.
Module Q4J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhI QZ Qy3 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q8n Qa6 Q8V QaB QaZ QbB QeQ Qbc QaN QdB.
Import panProps.
Definition Ybvu:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));Panop Mul[Var Local YvE;panLang.Const(n2w 24)]]:exp 64.
Definition YJx:=match YVo with While _ row=>row|_=>panLang.Skip end.
Definition Ybvv:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:YJx=Dec(strlit "acc")One Ybvu(Seq Ybve(Seq Ybvv Ybct)).
Proof. reflexivity. Qed.
Definition YTL {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=memory s(tx+n2w 208)%w=panSem.Word records/\ w2n(tx+n2w 208)%w+8<=w2n array/\ forall j,j<count ->let row:=YgW records(n2w j)24 in w2n row+8<=w2n array/\exists k,memory s row=panSem.Word k/\w2n k+27<=w2n tab.
Lemma Ybvw {F}(s t:state 64 F)tx records array tab n:YTL s tx records array tab n -> (forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->YTL t tx records array tab n.
Proof.
intros(V&Low&Rows)Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B&k&K&L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma Ybvx {F}(s:state 64 F)tx records j v:Ya s(strlit "tx")tx ->Ya s YvE(n2w j) ->memory s(tx+n2w 208)%w=panSem.Word records ->eval s Ybvu=Some v ->v=ValWord(YgW records(n2w j)24).
Proof.
intros T I Cell V;destruct(YBi s _ _ _ V)as(p&q&L&Scale& ->).
pose proof(Ym0 _ _ _ _(Ybh s _ _ _ T)L)as W;rewrite Cell in W;injection W as<-.
cbn[eval extra.OPT_MMAP]in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q))in Scale;injection Scale as<-;reflexivity.
Qed.
Theorem Ybvy {F}(s t:state 64 F)tx records array tab n j:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YvE(n2w j) ->YTL s tx records array tab n ->YO1 s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->evaluate(YJx,s)=(None,t) ->YTL t tx records array tab n/\YO1 t tab array(j+2) /\ Ya t YvE(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
destruct Rows as(C&Low&All);pose proof(Ybvx s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya1 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya1 _ _ _ _ Tail)as(z&Bump&Next).
destruct(YcZ _ _ _ _ Bump)as(w&_& ->);destruct(YcZ _ _ _ _ Next)as(w2&_& ->).
pose proof(All j J)as(_&key&Cell&KeyLow).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en YvE(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(YgW records(n2w j)24))by apply YaT.
pose proof(Ybvj en u tab array j _ key Ae Ie Re Cell ltac:(lia)KeyLow Old Put)as Extended.
assert(Dst:eval en Ybvd=Some(ValWord(YgW array(n2w(j+1))8))).
{ cbn[Ybvd eval extra.OPT_MMAP];rewrite Ae,(Ybh en _ _ _ Ie),word_add_n2w.
unfold YgW;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybh en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(_&Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite Ybvg in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(Ybvw s u tx records array tab n(conj C(conj Low All))Below)|split;[exact Extended|]].
pose proof(YhZ YvE YJx 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Q4J.
Module Q4K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QaO Qy3 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q8n Qa6 Q8V QaN QdM.
Import panProps.
Import Q4J QaO.
Definition Ybvz:=Cmp asm.Less(Var Local YvE)(Var Local(strlit "nal")):exp 64.
Lemma Ybw0 {F}(s:state 64 F)j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->j<=n ->n<INT_MIN 64 ->Ya s YvE(n2w j) ->Ya s(strlit "nal")(n2w n) ->eval s Ybvz=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn[eval Ybvz];rewrite I,Nl;cbn[ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct(N.leb_spec(INT_MIN 64)j);[lia|];destruct(N.leb_spec(INT_MIN 64)n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Ybw1 {F} tx records array tab n:forall j(s t:state 64 F),Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YvE(n2w j) ->Ya s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->YTL s tx records array tab n ->YO1 s tab array(j+1) ->evaluate(YVo,s)=(None,t) ->YO1 t tab array(n+1).
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t T A I Nl J Room Rows Old Run.
assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
change(evaluate(While Ybvz YJx,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybw0 s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;replace n with j by lia;exact Old. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YJx,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ YJx eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(Ybvy(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru&Bu&Iu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YJx eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaO.Ybf(strlit "al_addrs")YJx eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaO.Ybf(strlit "nal")YJx eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
apply(IH(clock u)ltac:(lia) (j+1)u eq_refl t Tu Au Iu Nu ltac:(lia)Room Ru);[replace(j+1+1)with(j+2)by lia;exact Bu|exact Run].
Qed.
End Q4K.
Module QaG8.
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
Import QaZ QaY Qgv QfC QbB QaN.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8Q QJz Qi2 Qa8R.
Lemma Ybw2 {F}(s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->n<dimword 64 ->eval s(fst(fst Ya14))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybh _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem Ybw3 {F} base n:forall(s t:state 64 F)i,code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(Y1h,s)=(None,t) ->exists stop,Ya t(strlit "i")(n2w stop) /\stop<=n/\n-stop<136/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ forall frame,Yiy(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t i C Nw I B Le Fit E;unfold Y1h in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ybw2 s n i Nw I Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YuF hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YGq]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya1 _ _ _ _ Body)as(v&Call&Next).
pose proof(Yh8 _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body)as Dec.
destruct(YcZ _ _ _ _ Next)as(w&V& ->);rewrite(Ybh _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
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
- intros frame D Own;apply(Keep frame D);exact(YbIF(dec_clock s)v(local_arg "stp")YGq base C B Call frame D Own).
Qed.
End QaG8.
Module QaG9.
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
Import QaY Qgv QfC Qa1 QaD QaN.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qaz Qi2 QqB Qbb.
Import QeT ProtectedGlobal Qa2.
Import alignment.
Import Qf7 Qa8S QN QvJ QaG8.
Lemma Ybw4 {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1D,s)=(Some(panSem.Return ret),t) ->forall frame,YyR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(YdE Y1h Ya1A entry last ret(fun a b v R=>YuF Y1h eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybw3 st n entry u 0 C Ns Z S ltac:(lia)Fit Loop)as(stop&Idx&Le&Small&Other&W).
pose proof(YbP(strlit "keccak_pad")_(@YbL F _ 6)Y1h eq_refl entry u None C Loop)as Gu.
refine(YbIe u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbIT frame st Rs(proj1 P))Own).
Qed.
Theorem Ybw5 {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->forall frame,YyR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0l Ya1D))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaE Ya0l _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbIc entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(Yh8 _ _ _ _ Clear)as Lu.
refine(Ybw4 u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbII entry u _ _ W frame(proj1 P)Own).
Qed.
Lemma Ybw6 {F} (s t:state 64 F)src len dst st pad out n:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,YyR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(Ybw5 entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ybw7 {F}(s t:state 64 F)src len dst:code s=Yi ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s src)as[x|]in Args;[|discriminate Args].
destruct(eval s len)as[y|]eqn:L in Args;[|discriminate Args];destruct(eval s dst)as[z|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End QaG9.
Module QaGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhI QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q8n Qa6 Q8V QaN Qak Qdb.
Import panProps.
Import QaX QJ QaP QeT Qf7 Q8V.
Import alignment.
Import QaG9.
Definition Ybw8(array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n/\cell=YgW array(n2w j)8;holds:=fun mem=>forall j,j<n ->let slot:=YgW array(n2w j)8 in w2n slot+8<=w2n bound/\exists k,mem slot=panSem.Word k/\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J)as(Low&k&W&K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
Lemma Ybw9 array bound n st pad out:w2n st+200<=w2n array ->w2n pad+136<=w2n array ->w2n array+n*8<=w2n out ->YyR(Ybw8 array bound n)st pad out.
Proof.
intros State Pad End;unfold YyR,Yiy;cbn[cells Ybw8].
repeat split;intros a(j&J& ->)Over;pose proof(Ybvg array j ltac:(pose proof(w2n_lt out);lia))as V;unfold Yn5 in Over;lia.
Qed.
Definition YbwA:prog 64:=match find_binding(strlit "txh")Yag with|Some(DecCall _ _ _ _(Seq h _))=>h|_=>panLang.Skip end.
Definition YbwB:=RField 1(Var Local(strlit "enc")):exp 64.
Lemma YbwC {F}(s t:state 64 F)array bound count st pad out:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "txh")out ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n array ->w2n pad+136<=w2n array ->w2n array+count*8<=w2n out ->w2n out+32<=dimword 64 ->YO1 s bound array count ->evaluate(YbwA,s)=(None,t) ->YO1 t bound array count.
Proof.
intros C St Pad O As Ap Rs Rp End Ro Old Run.
destruct(Ybw7 s t(RField 0(Var Local(strlit "enc")))YbwB(Var Local(strlit "txh"))C Run)as(w&Len).
pose proof(w2n_lt w)as Small;rewrite<-(n2w_w2n w)in Len.
apply(Ybw6 s t(RField 0(Var Local(strlit "enc")))YbwB(Var Local(strlit "txh"))st pad out(w2n w)C St Pad O Len Small As Ap ltac:(pose proof(w2n_lt array);lia)ltac:(pose proof(w2n_lt array);lia)Ro Run(Ybw8 array bound count) (Ybw9 array bound count st pad out Rs Rp End)Old).
Qed.
End QaGA.
Module Q2W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qy3 QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q8n Qa6 QaM Q8V Qbc QaN Qak Qdb.
Import panProps.
Import Q4J Q4K QaX QJ Qbc.
Definition YvF:=match find_binding(strlit "al_keys")Yag with Some b=>b|_=>panLang.Skip end.
Definition YY1:=match find_binding(strlit "al_addrs")Yag with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition YbwD:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:YY1=Seq Ybvf(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YvE One(panLang.Const(n2w 0))(Seq YVo YvF))).
Proof. reflexivity. Qed.
Theorem YbwE {F}(s t:state 64 F)tx records array tab n be key:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->YTL s tx records array tab n ->follows_route YbwD YY1 s YvF t ->YO1 t tab array(n+1).
Proof.
intros T A Nl Be Cell Low Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst.
match goal with E:evaluate(Ybvf,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(Ybvi s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(_&Keep).
assert(Ru:YTL u tx records array tab n)by(apply(Ybvw s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
destruct(Ybl _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YVo,?st)=(None,?last) |- _=>apply(Ybw1 tx records array tab n 0 st last);[apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact T]]|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaT|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|apply N.le_0_l|exact Room|exact Ru|exact First|exact E]end.
Qed.
End Q2W.
Module QaGB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdt QaH QhC QtE Qbp QnV Qh8.
Import alignment.
Import Qag Qcd.
Local Opaque Yi guestAst evaluate.
Import QfC Q8n Q8V QaZ QaGA QaP.
Definition YbwF:=match find_binding(strlit "txh")Yag with Some p=>p|_=>panLang.Skip end.
Definition YbwG:=match YbwF with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YbwH:=[binding_tail;seq_second;seq_second;seq_second;seq_second;seq_second].
Definition YbwI:=YLK YbSO YPR.
Lemma YbwJ:unique_route YbwH YbwI YbwF Y0z.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YbwK:=Ydx(map strlit["keccak256";"keccak_absorb_block";"keccak_f1600";"memzero";"memcpy"]).
Lemma YbwL:forallb(entry_ok(strlit "heap_ptr")YbwK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbwM:= [(176,loc "txh");(184,RField 0(loc "intrinsic"));(192,RField 1(loc "intrinsic"))].
Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail)end.
Definition YbwN {F}(s:state 64 F)(fs:list(N*exp 64)):=forall off e,In(off,e)fs ->exists w,forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w).
Lemma YbwO:before_mark YbwI YbwG=Seq YbwA(write_receipt_fields YbwM).
Proof. reflexivity. Qed.
Lemma YbwP {F} fs(s t:state 64 F)te array bound count:Ya s(strlit "te")te ->YbwN s fs ->(forall off e,In(off,e)fs ->off<200) ->w2n te+200<=w2n array ->w2n array+count*8<=w2n bound ->evaluate(write_receipt_fields fs,s)=(None,t) ->YO1 s bound array count ->YO1 t bound array count.
Proof.
revert s;induction fs as[|[off e]fs IH];intros s Te Values Sizes Room End Run Old.
- cbn[write_receipt_fields]in Run;destruct(Ya1 _ _ _ _ Run)as(u&A&B);rewrite evaluate_eqn in A,B;injection A as<-;injection B as<-;exact Old.
- destruct(Ya1 _ _ _ _ Run)as(u&Put&Tail);destruct(Values off e(or_introl eq_refl))as(w&Vw);pose proof(Vw s eq_refl)as W.
pose proof(YbS s u _ _ _ _(Ybh _ _ _ _ Te)W Put)as(_&_&Keep).
destruct(Ybl _ _ _ _ Put)as(Loc&Gl).
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite Loc;exact Te).
assert(Offset:off<200)by(exact(Sizes off e(or_introl eq_refl))).
apply(IH u Tu);[|intros o v V;exact(Sizes o v(or_intror V))|exact Room|exact End|exact Tail|].
+intros o v V;destruct(Values o v(or_intror V))as(k&K).
exists k;intros z L;apply K;congruence.
+intros j J;destruct(Old j J)as(L&k&K&Low);split;[exact L|exists k;split;[|exact Low]].
rewrite Keep;[exact K|intro Eq;pose proof(Ybvg array j ltac:(pose proof(w2n_lt bound);lia))as Pos;rewrite Eq,Yo in Pos by(pose proof(w2n_lt array);lia);lia].
Qed.
End QaGB.
Module QaGC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qdt QhC QtE QbE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaGB Q6g.
Definition YbwQ(p:prog 64):=match p with DecCall k _ f[Const b](Seq(Call _ h _)_)=>bool_decide(k=strlit "txh")&&bool_decide(f=strlit "alloc")&&bool_decide(b=n2w 32)&&bool_decide(h=strlit "keccak256")|_=>false end.
Definition YbwR:=spine_route YbwQ validated_tail.
Example validated_hash_route:unique_route(binding_tail::YbwR)YbwQ YaeS YbwF/\ slot_route(strlit "intrinsic")YbwR validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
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
Import QN QT QJ Qaf QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaGB Q6g QhO QaGC.
Lemma YbwS {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YbwF s ->exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMo regular floor).
Proof.
intros C At;destruct validated_hash_route as(Route&Frame).
destruct(YeO _ _ _ _ _ _ Route C At)as(en&Site&q&b& [= <-] &Edge&Tail).
pose proof(YJ _ _ C _ _ Site)as Ce.
destruct(YlU _ _ _ _ _ _ _ _ en b Route Ce Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(Yh guestFn_validate_transaction,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YaMp(set_locals ls(dec_clock en))z val Ce Body)as(g&reg&fl&_& -> &_).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
exists reg,fl;rewrite(YmY YbwR YbwQ validated_tail YbwF(strlit "intrinsic")bound s(proj2 Route)Frame(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ce)Tail).
unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbwT {F}(s:state 64 F)out regular floor:Ya s(strlit "txh")out ->FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMo regular floor) ->YbwN s YbwM.
Proof.
intros O I off e[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]].
- exists out;intros u L;unfold loc;cbn[eval];rewrite L;exact O.
- exists regular;intros u L;cbn[eval loc];rewrite L,I;reflexivity.
- exists(n2w 0);intros u L;cbn[eval loc];rewrite L,I;reflexivity.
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
Import QN QT QJ QaI QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qdt QhC QtE Qcz QeA QbE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaG4 Qac QaG6 Qzo QaG7 QaCi.
Definition YbwU {F}(start:state 64 F):=forall en msg,reached QG.entry_call start Y0z en ->Yn en msg ->Ybvl en msg msg.
Theorem YbwV {F}(start:state 64 F):mapped start ->YbwU start ->Ybvq start.
Proof.
intros M Inputs s msg tab At Msg Hp Room.
destruct(YeO _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(YlU _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(Ybvs(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Keep).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ B Me).
pose proof(YmY _ _ _ _(strlit "m")b s Ybdv(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaT;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(Inputs en m Site Ptr)as(array&n&A&Nl&Min&End&Old).
assert(Ar:Ya b(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Nb:Ya b(strlit "nal")n)by(apply Yat;[discriminate|exact Nl]).
exists array,n;split;[unfold Ya;rewrite(YmY _ _ _ _(strlit "al_addrs")b s Ybdv eq_refl(proj1 Mb)Path);exact Ar|split].
- unfold Ya;rewrite(YmY _ _ _ _(strlit "nal")b s Ybdv eq_refl(proj1 Mb)Path);exact Nb.
- split;[exact Min|split;[exact End|]].
pose proof(Yts _ _ _ _ _ b s Ybdv(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfM _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(Ybdu,b)=(None,last))in Run.
pose proof(f_equal fst Eq)as Out;change(memory last=memory s)in Out.
assert(Small:w2n m+176<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Ybvt _ installed_message_fields b last m Mb Mm Small Run)as(_&_&Frame).
intros j J;destruct(Old j J)as(Low&k&Cell&Bound);split;[lia|exists k;split;[|lia]].
rewrite<-Out,Frame by exact Low;exact(eq_trans(Keep Small _ Low)Cell).
Qed.
End QaGE.
Module QKd.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG QcS Qke QaJ Qci QgF QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaJ Qav QPU.
Import alignment.
Import QtB Qan QlJ QcS Qcm.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "alloc") &&List.existsb(fun name=>bool_decide(name=k))(map strlit["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(YaG transaction_array_mark YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site transaction_array_mark YKB a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaS _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y9K entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaG transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaG transaction_array_mark YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS transaction_array_mark YjP array_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QKd.
Module QaGF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QhI QaP QeT Q2W QaY QaZ Qub QhT Qaa QU QbB.
Import asm.
Definition YbwW:=match YvF with|DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ inner)_)))))_)))=>inner|_=>panLang.Skip end.
Definition YbwX:=indexed_address(strlit "al_keys")(strlit "k")52.
Definition YbwY:exp 64:=Op Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)].
Definition YbwZ:=match YbwW with Seq(panLang.Call _ _[_;a;_])(Seq(panLang.Call _ _[_;b;_])_) =>(a,b)|_=>(panLang.Const(n2w 0),panLang.Const(n2w 0))end.
Definition Ybwa(x:mlstring):prog 64:=panLang.Assign Local x(increment x(n2w 1)).
Example key_copy_shape:YbwW=Seq(copy_call YbwX(fst YbwZ)(panLang.Const(n2w 20))) (Seq(copy_call YbwY(snd YbwZ)(panLang.Const(n2w 32))) (Seq(Ybwa(strlit "k"))(Ybwa(strlit "j")))).
Proof. reflexivity. Qed.
Definition Ybwb(keys:word 64)(k:N):=w2n keys+52*k<=heapEnd+32.
Theorem Ybwc {F}(s t:state 64 F)keys k:mapped s ->Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->Ybwb keys k ->evaluate(YbwW,s)=(None,t) ->Ya t(strlit "k")(n2w(k+1)) /\Ybwb keys(k+1) /\ forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys K Room Run;unfold Ybwb in*;rewrite key_copy_shape in Run.
destruct(Ya1 _ _ _ _ Run)as(u&One&Tail);destruct(Ya1 _ _ _ _ Tail)as(v&Two&Rest).
destruct(Ya1 _ _ _ _ Rest)as(w&Inc&Next).
set(base:=YgW keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,YgW;rewrite word_mul_n2w;apply Yo;change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia).
assert(D:eval s YbwX=Some(ValWord base))by(exact(Yvc s _ _ _ _ _ Keys K)).
destruct(QhT.copy_call_range s u YbwX(fst YbwZ) (panLang.Const(n2w 20))base 20(proj1 M)D eq_refl eq_refl ltac:(change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia)One)as(Lu&W1).
assert(Du:eval u YbwX=Some(ValWord base))by(apply Yvc;unfold Ya;rewrite Lu;assumption).
assert(D2:eval u YbwY=Some(ValWord(base+n2w 20)%w)).
{ unfold YbwY;cbn[eval extra.OPT_MMAP];rewrite Lu;unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yo;change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia).
pose proof(YI _ _ _ _ One M)as Mu.
destruct(QhT.copy_call_range u v YbwY(snd YbwZ) (panLang.Const(n2w 32))_ 32(proj1 Mu)D2 eq_refl eq_refl ltac:(change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia)Two)as(Lv&W2).
assert(Writable:YJv(base+n2w 20)%w).
{ apply NNPP;intro No;pose proof(Ya3f u YbwY(snd YbwZ)_ Mu D2 No)as Fail;unfold fails in Fail;change(evaluate(discard "memcpy" [YbwY;snd YbwZ;panLang.Const(n2w 32)],u)=(None,v))in Two;rewrite Two in Fail;exact Fail. }
unfold YJv in Writable.
destruct(YcZ _ _ _ _ Inc)as(kw&Vk& ->);destruct(YcZ _ _ _ _ Next)as(jw&Vj& ->).
assert(Kv:Ya v(strlit "k")(n2w k))by(unfold Ya;rewrite Lv,Lu;exact K).
rewrite(Ybh _ _ _ _ Kv),word_add_n2w in Vk;injection Vk as<-.
split;[apply Yat;[discriminate|apply YaT]|split;[lia|]].
intros a Low;change(memory v a=memory s a);rewrite W2,W1 by(left;lia);reflexivity.
Qed.
End QaGF.
Module Q8g.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Q2W QaZ QU QbB.
Import asm.
Import QaGF QAc QaB QYC Q4J.
Definition YZE:=match YvF with DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _ row)_)))=>row|_=>panLang.Skip end.
Definition Ybwd:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nal")):exp 64.
Definition Ybwe:=Cmp Less(Var Local(strlit "j"))(Var Local(strlit "ns")):exp 64.
Definition Ybwf {F}(initial:state 64 F)(keys:word 64)(s:state 64 F):=mapped s/\Ya s(strlit "al_keys")keys/\(exists k,Ya s(strlit "k")(n2w k) /\Ybwb keys k) /\ forall a,w2n a+8<=w2n keys ->memory s a=memory initial a.
Lemma Ybwg {F}(initial s t:state 64 F)keys:Ybwf initial keys s ->mapped t ->FLOOKUP(locals t)(strlit "al_keys")=FLOOKUP(locals s)(strlit "al_keys") ->FLOOKUP(locals t)(strlit "k")=FLOOKUP(locals s)(strlit "k") ->memory t=memory s ->Ybwf initial keys t.
Proof. intros(_&A& (k&K&R) &W)M Ak Kk Mem;split;[exact M|split;[unfold Ya;rewrite Ak;exact A|split;[exists k;unfold Ya;rewrite Kk;auto|intros a L;rewrite Mem;exact(W a L)]]]. Qed.
Lemma Ybwh {F}(initial s t:state 64 F)keys:Ybwf initial keys s ->evaluate(While Ybwe YbwW,s)=(None,t) ->Ybwf initial keys t.
Proof.
apply(Ybn3(Ybwf initial keys)Ybwe YbwW eq_refl(fun _ H=>H)).
intros u v(M&Keys& (k&K&R) &W)Run.
destruct(Ybwc u v keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaO.Ybf(strlit "al_keys")YbwW eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma Ybwi {F}(initial s t:state 64 F)keys:Ybwf initial keys s ->evaluate(While Ybwd YZE,s)=(None,t) ->Ybwf initial keys t.
Proof.
apply(Ybn3(Ybwf initial keys)Ybwd YZE eq_refl(fun _ H=>H)).
intros u v Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One Ybvu(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While Ybwe YbwW)(Ybwa(strlit "i"))))),u)=(None,v))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(YdV _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(YdV _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya1 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:Ybwf initial keys st)by(apply(Ybwg initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybwh initial _ d keys E Loop)as Mid.
destruct(YcZ _ _ _ _ Next)as(w&V& ->).
apply(Ybwg initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb0b by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.
End Q8g.
Module Q9U.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Q2W QU QbB.
Import asm.
Import QaGF Q8g.
Definition Ybwj:=match YvF with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YQg:=match Ybwj with Dec _ _ _(Seq _(Seq _ rest))=>rest|_=>panLang.Skip end.
Definition Ybwk:=[declaration_tail;seq_second;seq_second].
Lemma Ybwl:Ybwj=Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While Ybwd YZE)YQg)).
Proof. reflexivity. Qed.
Theorem Ybwm {F}(s t:state 64 F)keys:mapped s ->Ya s(strlit "al_keys")keys ->w2n keys<=w2n Yy ->follows_route Ybwk Ybwj s YQg t ->forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys Fit Path;rewrite Ybwl in Path.
destruct Path as(q&u& [= <-] &K0&q2&v& [= <-] &SetI&q3&w& [= <-] &Loop&_& ->).
inversion K0;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion SetI;subst;match goal with E:evaluate(panLang.Assign _ _ _,_)=(None,_)|-_=>destruct(YcZ _ _ _ _ E)as(iv&_& ->)end.
inversion Loop;subst.
lazymatch goal with E:evaluate(While Ybwd YZE,?st)=(None,?last)|-_=>assert(I:Ybwf s keys st); [split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Keys]]|split;[exists 0;split;[apply Yat;[discriminate|apply YaT]|unfold Ybwb;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia]|reflexivity]]]|exact(proj2(proj2(proj2(Ybwi s st last keys I E))))]end.
Qed.
End Q9U.
Module Q4s.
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
Import Q8n Qa6 Qax Qbc QaN Qak.
Import panProps.
Import Q4J QaX QJ Qbc Q2W QbE Qad Qae.
Import alist.
Definition Ybwn:=Panop Mul[increment(strlit "nal")(n2w 1);panLang.Const(n2w 8)]:exp 64.
Definition Yn8:=DecCall(strlit "al_addrs")One(strlit "alloc")[Ybwn]YY1.
Example address_array_route:unique_route(binding_tail::YbwD)(Yfu "al_keys")Yn8 YvF.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybwo {F}(s u:state 64 F)array n:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->child_run Yn8 s YY1 u ->let stop:=Yac array(n2w((n+1)*8))in Ya u(strlit "al_addrs")array/\w2n array+(n+1)*8<=w2n stop/\w2n stop<=w2n Yy/\ memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord stop) /\ locals u=locals s|+ (strlit "al_addrs",ValWord array).
Proof.
intros C H Fit Nl Small Edge;destruct(YlU _ _ _ _ _ _ _ _ s u address_array_route C Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
assert(Bytes:eval s Ybwn=Some(ValWord(n2w((n+1)*8)))).
{ cbn[Ybwn eval extra.OPT_MMAP];rewrite(Ybh _ _ _ _ Nl);change(Some(ValWord((((n2w n:word 64)+n2w 1)*n2w 8)%w))=Some(ValWord(n2w((n+1)*8))));rewrite word_add_n2w,word_mul_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st z _ ret C eq_refl Call)as(p&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by exact Small.
cbn zeta;split;[apply YaT|split;[exact Space|split;[exact Lim|split;[exact Mem|split;[exact G|reflexivity]]]]].
Qed.
Theorem Ybwp {F}(s t:state 64 F)tx records array tab n be key:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n(Yac array(n2w((n+1)*8)))<=w2n tab ->YTL s tx records array tab n ->follows_route(binding_tail::YbwD)Yn8 s YvF t ->YO1 t tab array(n+1).
Proof.
intros C H Fit Small T Nl Be Cell Low End Rows(q&u& [= <-] &Edge&Path).
destruct(Ybwo s u array n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
apply(YbwE u t tx records array tab n be key);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- unfold YTL in*;rewrite Mem;exact Rows.
Qed.
End Q4s.
Module Qfm.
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
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qan QlJ Qcm Qlq QG QbH Qke Qaq Qcg.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qcg Qaq QbH Qav Qfa.
Import alignment.
Import Qan QlJ QKd Qak QaS Qcm QoF.
Definition YmT(f:funname):=negb(bool_decide(f=strlit "main")).
Example permanent_sponge_checks:forallb(YaG YmN YmT)(functions guestAst)=true/\ excludes_site YmN YmT YE8=true/\ check_marks[]YE8=true/\Yg2 YE8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybwq {F}(s a b c:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(Ygu,s)=(None,a) ->evaluate(Yne,a)=(None,b) ->evaluate(YnI,b)=(None,c) ->YaK(w2n YG)(globals c).
Proof.
intros M Base Mem Sha Sponge.
pose proof(YI _ _ _ _ Mem M)as Ma;pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbKo s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(YbKp a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
destruct(YbM _ _ _ _ _ Sponge Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "keccak_init")=Some([],(Yh guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbIo(set_locals ls(dec_clock b))z _ val(proj1 Mb)Hb ltac:(vm_compute;discriminate)Call)as(_&Ptr&_).
exists YG;split;[exact Ptr|split;[apply N.le_refl|vm_compute;discriminate]].
Qed.
Theorem Ybwr {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnV YE8 c(w2n YG)Cc _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End Qfm.
Module QaGG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE Qbp Qcz QeA QbE QnV Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Q2W QaGB Q4s.
Lemma Ybws {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::YbwD)Yn8 s YvF t ->Ya t(strlit "al_addrs")hp/\ Ya t(strlit "nal")(n2w n) /\ Yn t(Yac hp(n2w((n+1)*8))) /\ w2n hp+(n+1)*8<=w2n(Yac hp(n2w((n+1)*8))).
Proof.
intros C H Fit Nl Small(q&u& [= <-] &Edge&Path).
destruct(Ybwo s u hp n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
assert(Cu:code u=Yi)by exact(YfB _ _ _ _ C Edge).
pose proof(proj2 address_array_route)as Route.
split;[unfold Ya;rewrite(YmY YbwD(Yfu "al_keys")YY1 YvF(strlit "al_addrs")u t Route eq_refl Cu Path);exact A|split].
- unfold Ya;rewrite(YmY YbwD(Yfu "al_keys")YY1 YvF(strlit "nal")u t Route eq_refl Cu Path),L,FLOOKUP_UPDATE;exact Nl.
- split;[|exact Room].
pose proof(Yts YbwD(Yfu "al_keys") (Yfu "al_keys")YY1 YvF u t Route eq_refl Cu Path)as Pre.
destruct(YfM _ _ _ _ _ Pre)as(z&Run&Eq).
pose proof(Yap _ _ YbwL(before_mark(Yfu "al_keys")YY1,u)Cu eq_refl _ _ Run)as Glob.
pose proof(f_equal snd Eq)as Gz;change(globals z=globals t)in Gz.
unfold Yn;rewrite<-Gz;change(FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals u)(strlit "heap_ptr"))in Glob;rewrite Glob,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaGG.
Module QaGH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE Qbp Qcz QeA QbE QnV Qbc Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Q2W QaGB.
Import asm.
Import Q9U QeQ.
Definition Ybwt(p:prog 64):=match p with Seq(panLang.Store _(Var Local nm))_=>bool_decide(nm=strlit "al_addrs")|_=>false end.
Lemma Ybwu:unique_route(binding_tail::Ybwk)Ybwt YvF YQg.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ybwv {F}(s t:state 64 F)keys:mapped s ->Yn s keys ->w2n keys<=w2n Yy ->follows_route(binding_tail::Ybwk)YvF s YQg t -> (forall a,w2n a+8<=w2n keys ->memory t a=memory s a) /\exists stop,Yn t stop/\w2n keys<=w2n stop<=w2n Yy.
Proof.
intros M H Fit(q&u& [= <-] &Edge&Path).
destruct(YlU _ _ _ _ _ _ _ _ s u Ybwu(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YBi _ _ _ _ V)as(p&r&_&_& ->).
unfold lookup_code in L;rewrite(proj1 M),Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Call M).
split.
- intros a Low;rewrite(Ybwm b t keys Mb(YaT _ _ _)Fit Path a Low);exact(f_equal(fun mem=>mem a)Mem).
- pose proof(proj2 Ybwu)as Route.
pose proof(Yts Ybwk Ybwt Ybwt Ybwj YQg b t Route eq_refl(proj1 Mb)Path)as Pre.
destruct(YfM _ _ _ _ _ Pre)as(last&Run&Eq).
pose proof(Yap _ _ YbwL(before_mark Ybwt Ybwj,b) (proj1 Mb)eq_refl _ _ Run)as Gl.
pose proof(f_equal snd Eq)as Et;change(globals last=globals t)in Et.
exists(Yac keys(p+r)%w);split;[unfold Yn;rewrite<-Et;change(FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in Gl;rewrite Gl,G,FLOOKUP_UPDATE;reflexivity|specialize(Space Fit);lia].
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qdt QhC QtE Qbp Qcz QeA QbE QnV Qbc Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC Q8n Qac QaGA QaP QaGB QaY QaZ QhO QaGD QaGE QKd Qan.
Definition Ybww {F}(s:state 64 F)(out:word 64):=exists array n te,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\Ya s(strlit "te")te/\ w2n YG<=w2n array/\w2n array+w2n(n+n2w 1)%w*8<=w2n out/\YO1 s out array(w2n(n+n2w 1)%w) /\w2n te+200<=w2n array.
Definition Ybwx {F}(start:state 64 F):=forall s out,reached QG.entry_call start YbwF s ->Yn s out ->Ybww s out.
Lemma Ybwy:forall off e,In(off,e)YbwM ->off<200.
Proof. intros off e[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];lia. Qed.
Lemma Ybwz:spine_check(tl YbwH)YbwI YbwI YbwG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ybx0 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybwx start ->YbwU start.
Proof.
intros M Base Inputs last msg At Msg;destruct(YeO _ _ _ _ _ _ YbwJ(proj1 M)At)as(en&Site&q&v& [= <-] &Edge&Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YlU _ _ _ _ _ _ _ _ en v YbwJ(proj1 Me)Edge)as(pc&ls&rt&ret&mid& (vs&Args&Look&Tick) &Call& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st mid(n2w 32)ret(proj1 Me)eq_refl Call)as(out&Hp&Space&Lim& -> &Mem&G)end.
destruct(Inputs en out Site Hp)as(array&n&te&A&Nl&T&Min&End&Old&TeLow).
destruct(transaction_sponge_workspace start en YbwF M Base eq_refl Site)as(St&Pad&As&Ap&Above&Stop).
set(st:=Yc2)in*;set(pad:=Yc1)in*.
assert(Rs:w2n st+200<=w2n array)by lia;assert(Rp:w2n pad+136<=w2n array)by lia.
destruct(transaction_array_heap start en YbwF M Base eq_refl Site)as(h&Hh&_&Fit&_).
change(Yn en out)in Hp;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
specialize(Space Fit);change(w2n out+32<=w2n(Yac out(n2w 32)))in Space.
destruct(YbwS start en(proj1 M)Site)as(regular&floor&Intr).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Call Me).
assert(Ob:Ya b(strlit "txh")out)by apply YaT.
assert(Tb:Ya b(strlit "te")te)by(apply Yat;[discriminate|exact T]).
assert(Stb:FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord st))by(change(globals b)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(Pb:FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord pad))by(change(globals b)with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(Ib:FLOOKUP(locals b)(strlit "intrinsic")=Some(YaMo regular floor))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Intr).
pose proof(Yts(tl YbwH)YbwI YbwI YbwG Y0z b last(proj2 YbwJ)Ybwz(proj1 Mb)Path)as Prefix.
destruct(YfM _ _ _ _ _ Prefix)as(z&Run&Eq).
change(evaluate(before_mark YbwI YbwG,b)=(None,z))in Run.
rewrite YbwO in Run;destruct(Ya1 _ _ _ _ Run)as(u&Hash&Fields).
pose proof(Yap _ _ YbwL(Seq YbwA(write_receipt_fields YbwM),b) (proj1 Mb)eq_refl _ _ Run)as GH.
pose proof(f_equal snd Eq)as Gz;change(globals z=globals last)in Gz.
change(FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals mid)(strlit "heap_ptr"))in GH.
unfold Yn in Msg;rewrite Gz,Msg,G,FLOOKUP_UPDATE in GH;injection GH as ->.
pose proof(Yh8 _ _ _ _ Hash)as Lu.
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite Lu;exact Tb).
assert(Ou:Ya u(strlit "txh")out)by(unfold Ya;rewrite Lu;exact Ob).
assert(OldB:YO1 b out array(w2n(n+n2w 1)%w))by(unfold YO1;change(memory b)with(memory mid);rewrite Mem;exact Old).
pose proof(YbwC b u array out _ st pad out(proj1 Mb)Stb Pb Ob As Ap Rs Rp End ltac:(pose proof(w2n_lt(Yac out(n2w 32)));lia)OldB Hash)as Hashed.
pose proof(YbwP _ u z te array out _ Tu(YbwT u out regular floor Ou ltac:(rewrite Lu;exact Ib))Ybwy TeLow End Fields Hashed)as Written.
exists array,n;split;[unfold Ya;rewrite(YmY(tl YbwH)YbwI YbwG Y0z(strlit "al_addrs")b last(proj2 YbwJ)eq_refl(proj1 Mb)Path);apply Yat;[discriminate|exact A]|split].
- unfold Ya;rewrite(YmY(tl YbwH)YbwI YbwG Y0z(strlit "nal")b last(proj2 YbwJ)eq_refl(proj1 Mb)Path);apply Yat;[discriminate|exact Nl].
- split;[change(w2n YG)with 2701132496 in Min;lia|split;[lia|]];intros j J;destruct(Written j J)as(L&k&K&Bound).
pose proof(f_equal fst Eq)as Memz;change(memory z=memory last)in Memz;rewrite Memz in K;split;[lia|exists k;split;[exact K|lia]].
Qed.
End QaGI.
Module QaGJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Q4J.
Lemma Ybx1 {F}(s:state 64 F)tx records array old new n:w2n old<=w2n new ->YTL s tx records array old n ->YTL s tx records array new n.
Proof. intros Le(T&Low&All);split;[exact T|split;[exact Low|intros j J;destruct(All j J)as(R&k&K&Bound);split;[exact R|exists k;split;[exact K|lia]]]]. Qed.
End QaGJ.
Module QaGK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qaj Qam Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QhC QtE QnV Qh8.
Import alignment.
Import Qcd.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QkN QaZ Qaa QU.
Import asm.
Import QeQ Qw4 Qaj QkN.
Definition Ybx2(k:mlstring):=Ydx(map strlit["al_addrs";"al_keys";"nkeys";"index"])k.
Definition Ybx3 {F}(s:state 64 F):=forall k,Ybx2 k=true ->forall v,FLOOKUP(locals s)k=Some v ->exists x,v=Val x.
Definition Ybx4(e:exp 64):=forall F(s:state 64 F)v,Ybx3 s ->eval s e=Some v ->exists x,v=Val x.
Lemma Ybx5 k:Ybx2 k=true ->Ybx4(Var Local k).
Proof. intros H F s v All V;exact(All k H v V). Qed.
Lemma Ybx6 ptr:Ybx4(panLang.Load One ptr).
Proof. intros F s v _;cbn[eval is_wf_shape];destruct(eval s ptr)as[[[a]| | ]|];try discriminate;unfold mem_load;cbn[mem_load_f];destruct(classical_dec _);try discriminate;intros[= <-];eauto. Qed.
Lemma Ybx7 x y:Ybx4(Op Add[x;y]).
Proof. intros F s v _ V;destruct(YBi s x y v V)as(a&b&_&_& ->);exists(panSem.Word(a+b)%w);reflexivity. Qed.
Definition Ybx8(p:prog 64):=forall F(s t:state 64 F)te,mapped s ->Ya s(strlit "te")te ->Ybx3 s ->w2n te+200<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\ forall a,w2n te+200<=w2n a ->memory t a=memory s a.
Lemma Ybx9 off e:off+8<=200 ->Ybx4 e ->Ybx8(panLang.Store(increment(strlit "te")(n2w off))e).
Proof.
intros L Width F s t te M Te Values Fit Run;split;[exact(proj2(Ybl _ _ _ _ Run))|].
intros a High;destruct(Yug _ _ _ _ Run)as(v&V);destruct(Width _ _ _ Values V)as(x& ->).
apply(Yabu _ _ _ _ _ _(Ybh _ _ _ _ Te)V Run);intro Eq;rewrite Eq,Yo in High by lia;lia.
Qed.
Definition YbxA:=Ydx(map strlit["tx_is_blob";"tx_is_setcode"]).
Lemma YbxB {F}:@read_env F YbxA.
Proof.
intros f H vs p ls rt L;apply YmZ in H;destruct H as[<-|[<-|[]]].
- assert(Fn:FLOOKUP Yi(strlit "tx_is_blob")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_blob,One)))by(vm_compute;reflexivity).
pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn L)as Eq;subst p.
exact(@Ygj F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_blob)eq_refl).
- assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn L)as Eq;subst p.
exact(@Ygj F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_setcode)eq_refl).
Qed.
End QaGK.
Module QIY.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qlq QG QcS Qke QaJ Qci QgF QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaJ Qav QPU.
Import alignment.
Import QcS Qdt Qdb Qak Q4s QaX QeA QbE.
Definition YeU(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(f=strlit "te_new")|_=>false end.
Example env_writers_exclusion:forallb(YaG YeU writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example env_init_exclusion:forallb(YaG YeU YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbxC {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YeU p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS YeU YjP env_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel YeU env_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Definition Yee:=match find_binding(strlit "te")Yag with Some b=>b|_=>panLang.Skip end.
Definition YbxD:=match Yee with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YbxE:=spine_route(Yfu "al_addrs")YbxD.
Example environment_to_addresses:unique_route(binding_tail::YbxE)(Yfu "al_addrs")Yee Yn8/\ spine_check YbxE(Yfu "al_addrs")(Yfu "al_addrs")YbxD=true/\slot_route(strlit "te")YbxE YbxD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QIY.
Module QQF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qph Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qkl Qep Qae Qa9y Qph QdA Qad.
Local Opaque evaluate Yi.
Theorem YbxF {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists te,Yn s te/\ret=ValWord te/\Yn t(Yac te(n2w 200)) /\ (w2n te<=w2n Yy ->w2n te+200<=w2n(Yac te(n2w 200))).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yre _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YML in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YYs in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbS2 st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 200))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 200))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QQF.
Module QaGL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdx QaD QhC QtE Qbp QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Q8V QaP QaZ Qaa QU.
Import asm.
Import Qw4 QaD Qdx.
Definition be_address(off:N):exp 64:=Op Add[Var Global(strlit "be");panLang.Const(n2w off)].
Definition YbxG:=panLang.Store(be_address 32)(panLang.Load One(increment(strlit "hdr")(n2w 24))).
Fixpoint after_beneficiary(p:prog 64):prog 64:=match p with|Seq(panLang.Store(Op Add[Var Global nm;panLang.Const off])_)b=>if(w2n off=?32) &&bool_decide(nm=strlit "be")then b else after_beneficiary b|Seq _ b=>after_beneficiary b|_=>panLang.Skip end.
Definition YbxH:=after_beneficiary Yaul.
Definition YbxI:=before_mark(YkW "execute_block")YbxH.
Lemma YbxJ {F}(s:state 64 F)be off:FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->eval s(be_address off)=Some(ValWord(be+n2w off)%w).
Proof. intro H;cbn[be_address eval extra.OPT_MMAP];rewrite H;change(Some(ValWord(be+(n2w off+n2w 0))%w)=Some(ValWord(be+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition YbxK(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t(be+n2w 32)%w=memory s(be+n2w 32)%w.
Lemma YbxL off e:40<=off<120 ->YbxK(panLang.Store(be_address off)e).
Proof. intros L F s t be M B Fit Run;split;[exact(proj2(Ybl _ _ _ _ Run))|].
apply(YsW s t(be_address off)e(be+n2w off)%w(w2n be+40)M(YbxJ s be off B));[rewrite Yo by lia;lia|exact Run|rewrite Yo by lia;lia].
Qed.
Lemma YbxM p q:YbxK p ->YbxK q ->YbxK(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya1 _ _ _ _ Run)as(u&X&Y);destruct(P F s u be M B Fit X)as(G&W);destruct(Q F u t be(YI _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(Gt&Wt);split;congruence. Qed.
Lemma YbxN:YbxK YbxI.
Proof. repeat first[apply YbxM|apply YbxL;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]]. Qed.
Theorem YbxO {F}(s t:state 64 F)be hdr key:mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->Ya s(strlit "hdr")hdr ->w2n be+120<dimword 64 ->memory s(hdr+n2w 24)%w=panSem.Word key ->evaluate(Seq YbxG YbxI,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\memory t(be+n2w 32)%w=panSem.Word key.
Proof.
intros M B H Fit K Run;destruct(Ya1 _ _ _ _ Run)as(u&Put&Rest).
pose proof(proj1(copy_address_value s u _ _ _ _ key(YbxJ _ _ _ B)(Ybh _ _ _ _ H)K Put))as Cell.
pose proof(proj2(Ybl _ _ _ _ Put))as G;assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord be))by(rewrite G;exact B).
destruct(YbxN F u t be(YI _ _ _ _ Put M)Bu Fit Rest)as(Gt&Keep);split;[rewrite Gt;exact Bu|rewrite Keep;exact Cell].
Qed.
End QaGL.
Module QaGM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qdt QhC QtE QbE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ.
Import asm.
Import Qw4 Qec.
Definition YbxP(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local dst;panLang.Const off])(Op Add[Var Local src;panLang.Const delta]))_=>bool_decide(dst=strlit "h") &&bool_decide(src=strlit "raw") &&(w2n off=?24)&&(w2n delta=?32)|_=>false end.
Definition YbxQ:=match prefix_target YbxP[]byte_tail with Some q=>q|_=>panLang.Skip end.
Definition YbxR:=match Ygh with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition YbxS:=spine_route Yb8s YbxR.
Definition YbxT:=spine_route YbxP byte_tail.
Definition YbxU:=YLK(seq_second::YbxT)YbxP.
Example raw_header_route:unique_route(declaration_tail::declaration_tail::YbxS)YbxU Ygh(Seq Yb8t byte_tail) /\ slot_route(strlit "raw")YbxS YbxR=true/\ unique_route(seq_second::YbxT)YbxP(Seq Yb8t byte_tail)YbxQ/\ slot_route(strlit "raw")YbxT byte_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaGM.
